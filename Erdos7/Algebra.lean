import Erdos7.Defs
import Erdos7.Corner

/-!
# Erdős #7: algebra of `F(s)`, monotonicity of `G`, tower bound

Statements copied verbatim from `Erdos7/Skeleton.lean` (same names); sources there.
Paper proofs:
* `lemma5_algebra`: cast `Fcorner_closed` to `ℚ`; `∏ s · ∏ (1 + M/s) = ∏ (s + M)` and
  `∏ s · Σ M/s = Σ_p M_p ∏_{q ≠ p} s_q` (all `s_p > 0`).
* `Gx_mono`: induction on `P`: `G_{a ∪ P}(x) = G_P(x) + x_a (∏_P (1 + x) - 1)`, and
  `y_a B - x_a A = y_a (B - A) + (y_a - x_a)(A - 1) ≥ 0` for `B ≥ A ≥ 1`, `y_a ≥ x_a ≥ 0`.
* `tower_union_bound`: union bound over `e ∈ [1, k]`; the class `c (mod p^e)` has at most
  `p^{k-e}` elements in `[0, p^k)` (`z ↦ z / p^e` is injective on it); `Σ_{e=1}^k p^{k-e} = M`.
* `towerRest_bounds`: complement of `tower_union_bound`, and `card_filter_le`.
-/

namespace Erdos7

open Finset

/-- Lemma 5 (algebra): `F(s) = Q + (∏_p s_p) · (G(x) - 1)` with `x_p = M_p / s_p` (all `s_p > 0`).
Source: `experiments/l3_proof_sketch.md` §3c (Lemma 5). -/
theorem lemma5_algebra (Q : ℕ) (hQ : 0 < Q) (s : ℕ → ℕ) (hs : ∀ p ∈ Q.primeFactors, 0 < s p) :
    (Fs Q s : ℚ) = Q + (∏ p ∈ Q.primeFactors, (s p : ℚ)) *
      (Gx Q.primeFactors (fun p => (Mp Q p : ℚ) / s p) - 1) := by
  have h : ((Fs Q s : ℤ) : ℚ) = (((Q : ℤ) - 2 * ∏ p ∈ Q.primeFactors, (s p : ℤ)
      + ∏ p ∈ Q.primeFactors, ((s p : ℤ) + Mp Q p)
      - ∑ p ∈ Q.primeFactors, (Mp Q p : ℤ) * ∏ q ∈ Q.primeFactors.erase p, (s q : ℤ) : ℤ) : ℚ) := by
    rw [Fcorner_closed Q hQ s]
  push_cast at h
  rw [h]
  have h1 : (∏ p ∈ Q.primeFactors, (s p : ℚ)) * ∏ p ∈ Q.primeFactors, (1 + (Mp Q p : ℚ) / s p) =
      ∏ p ∈ Q.primeFactors, ((s p : ℚ) + Mp Q p) := by
    rw [← Finset.prod_mul_distrib]
    refine prod_congr rfl fun p hp => ?_
    have : (s p : ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne'
    field_simp
  have h2 : (∏ p ∈ Q.primeFactors, (s p : ℚ)) * ∑ p ∈ Q.primeFactors, (Mp Q p : ℚ) / s p =
      ∑ p ∈ Q.primeFactors, (Mp Q p : ℚ) * ∏ q ∈ Q.primeFactors.erase p, (s q : ℚ) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun p hp => ?_
    have : (s p : ℚ) ≠ 0 := by exact_mod_cast (hs p hp).ne'
    rw [← Finset.mul_prod_erase _ _ hp]
    field_simp
  unfold Gx
  linear_combination -1 * h1 + h2

/-- `G` is monotone on the nonnegative orthant (all its monomials have coefficient `+1`).
Source: `experiments/l3_proof_sketch.md` §3c (G monoton). -/
theorem Gx_mono (P : Finset ℕ) (x y : ℕ → ℚ) (hx : ∀ p ∈ P, 0 ≤ x p)
    (hxy : ∀ p ∈ P, x p ≤ y p) : Gx P x ≤ Gx P y := by
  classical
  induction P using Finset.induction_on with
  | empty => simp [Gx]
  | @insert a P haP ih =>
    have hx' : ∀ p ∈ P, 0 ≤ x p := fun p hp => hx p (mem_insert_of_mem hp)
    have hxy' : ∀ p ∈ P, x p ≤ y p := fun p hp => hxy p (mem_insert_of_mem hp)
    have hxa : 0 ≤ x a := hx a (mem_insert_self a P)
    have hxya : x a ≤ y a := hxy a (mem_insert_self a P)
    have hA : (1 : ℚ) ≤ ∏ p ∈ P, (1 + x p) := by
      have := Finset.prod_le_prod (s := P) (f := fun _ => (1 : ℚ)) (g := fun p => 1 + x p)
        (fun _ _ => zero_le_one) (fun p hp => by linarith [hx' p hp])
      simpa using this
    have hAB : ∏ p ∈ P, (1 + x p) ≤ ∏ p ∈ P, (1 + y p) :=
      Finset.prod_le_prod (fun p hp => by linarith [hx' p hp])
        (fun p hp => by linarith [hxy' p hp])
    have hih := ih hx' hxy'
    unfold Gx at hih ⊢
    rw [prod_insert haP, prod_insert haP, sum_insert haP, sum_insert haP]
    nlinarith [mul_nonneg (le_trans hxa hxya) (sub_nonneg.mpr hAB),
      mul_nonneg (sub_nonneg.mpr hxya) (sub_nonneg.mpr hA)]

/-- A class `c (mod p^e)`, `e ≤ k`, has at most `p^{k-e}` representatives in `[0, p^k)`. -/
theorem card_class_le (p k e : ℕ) (hp : 0 < p) (he : e ≤ k) (c : ℤ) :
    ((Finset.range (p ^ k)).filter (fun z : ℕ => (z : ℤ) ≡ c [ZMOD ((p ^ e : ℕ) : ℤ)])).card
      ≤ p ^ (k - e) := by
  have hpe : 0 < p ^ e := pow_pos hp e
  calc _ ≤ (Finset.range (p ^ (k - e))).card := by
        apply Finset.card_le_card_of_injOn (fun z => z / p ^ e)
        · intro z hz
          have hz' : z ∈ (Finset.range (p ^ k)).filter
              (fun z : ℕ => (z : ℤ) ≡ c [ZMOD ((p ^ e : ℕ) : ℤ)]) := hz
          rw [Finset.mem_filter, Finset.mem_range] at hz'
          show z / p ^ e ∈ Finset.range (p ^ (k - e))
          rw [Finset.mem_range, Nat.div_lt_iff_lt_mul hpe, ← pow_add, Nat.sub_add_cancel he]
          exact hz'.1
        · intro z hz z' hz' hzz
          have h1 : z ∈ (Finset.range (p ^ k)).filter
              (fun z : ℕ => (z : ℤ) ≡ c [ZMOD ((p ^ e : ℕ) : ℤ)]) := hz
          have h2 : z' ∈ (Finset.range (p ^ k)).filter
              (fun z : ℕ => (z : ℤ) ≡ c [ZMOD ((p ^ e : ℕ) : ℤ)]) := hz'
          rw [Finset.mem_filter] at h1 h2
          have h3 : (z : ℤ) ≡ (z' : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)] := h1.2.trans h2.2.symm
          have h4 : z % p ^ e = z' % p ^ e := Int.natCast_modEq_iff.mp h3
          have h5 : z / p ^ e = z' / p ^ e := hzz
          rw [← Nat.div_add_mod z (p ^ e), ← Nat.div_add_mod z' (p ^ e), h4, h5]
    _ = p ^ (k - e) := Finset.card_range _

/-- Lemma 2 (tower bound): for `p` prime the classes `a(p^e) mod p^e`, `1 ≤ e ≤ k`, cover at
most `M = (p^k - 1)/(p - 1)` residues of `ℤ/p^k` (class `p^e` has `p^{k-e}` elements).
Source: `experiments/l3_proof_sketch.md` §2 (Lemma 2) / §3c. -/
theorem tower_union_bound (p k : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    ((Finset.range (p ^ k)).filter (fun z : ℕ => ∃ e ∈ Finset.Icc 1 k,
        (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)])).card ≤ (p ^ k - 1) / (p - 1) := by
  classical
  have hsub : (Finset.range (p ^ k)).filter (fun z : ℕ => ∃ e ∈ Finset.Icc 1 k,
        (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)]) =
      (Finset.Icc 1 k).biUnion (fun e => (Finset.range (p ^ k)).filter (fun z : ℕ =>
        (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)])) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hz, e, he, hze⟩
      exact ⟨e, he, hz, hze⟩
    · rintro ⟨e, he, hz, hze⟩
      exact ⟨hz, e, he, hze⟩
  rw [hsub]
  refine (Finset.card_biUnion_le).trans ?_
  calc ∑ e ∈ Finset.Icc 1 k, ((Finset.range (p ^ k)).filter (fun z : ℕ =>
        (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)])).card
      ≤ ∑ e ∈ Finset.Icc 1 k, p ^ (k - e) :=
        Finset.sum_le_sum fun e he => card_class_le p k e hp.pos (Finset.mem_Icc.mp he).2 _
    _ = (p ^ k - 1) / (p - 1) := by
        rw [← Nat.geomSum_eq hp.two_le]
        refine Finset.sum_nbij' (fun e => k - e) (fun i => k - i) ?_ ?_ ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_Icc] at he
          simp only [Finset.mem_range]
          omega
        · intro i hi
          simp only [Finset.mem_range] at hi
          simp only [Finset.mem_Icc]
          omega
        · intro e he
          simp only [Finset.mem_Icc] at he
          omega
        · intro i hi
          simp only [Finset.mem_range] at hi
          omega
        · intro e _
          rfl

/-- Box for `s_p`: `K_p ≤ s_p(a) ≤ p^{k_p}` (consequence of `tower_union_bound`).
Source: `experiments/l3_proof_sketch.md` §3c (kutu). -/
theorem towerRest_bounds (Q p : ℕ) (hp : p.Prime) (a : ℕ → ℤ) :
    Kp Q p ≤ towerRest Q p a ∧ towerRest Q p a ≤ p ^ Q.factorization p := by
  classical
  constructor
  · have h := tower_union_bound p (Q.factorization p) hp a
    have hsum := Finset.card_filter_add_card_filter_not
      (s := Finset.range (p ^ Q.factorization p)) (fun z : ℕ => ∃ e ∈ Finset.Icc 1
        (Q.factorization p), (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)])
    have hneg : (Finset.range (p ^ Q.factorization p)).filter (fun z : ℕ =>
          ¬ ∃ e ∈ Finset.Icc 1 (Q.factorization p), (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)]) =
        (Finset.range (p ^ Q.factorization p)).filter (fun z : ℕ =>
          ∀ e ∈ Finset.Icc 1 (Q.factorization p),
            ¬ (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)]) := by
      refine Finset.filter_congr fun z _ => ?_
      simp only [not_exists, not_and]
    unfold towerRest Kp Mp
    rw [hneg, Finset.card_range] at hsum
    generalize (p ^ Q.factorization p - 1) / (p - 1) = M at h ⊢
    generalize p ^ Q.factorization p = N at h hsum ⊢
    omega
  · unfold towerRest
    exact (Finset.card_filter_le _ _).trans (Finset.card_range _).le

end Erdos7
