import Erdos7.Defs

/-!
# Erdős #7: closed form of `F(s)` (`Fcorner_closed`)

Paper proof (source: `experiments/l3_proof_sketch.md` §3c, Lemma 5):
(0) For `d ∣ Q` put `T(d) = ∏_{p ∣ Q} g_p(v_p d)` with `g_p(0) = s_p`, `g_p(e) = p^{k_p - e}`.
(A) `Σ_{d ∣ n} ∏_{p ∣ n} g p (v_p d) = ∏_{p ∣ n} Σ_{e ≤ v_p n} g p e` for every `g`
    (induction over coprime factorizations).
(C) Fibre over the prime support `t ⊆ primeFactors Q`:
    `Σ_{d ∣ Q, primeFactors d = t} ∏_{p ∈ t} f p (v_p d) = ∏_{p ∈ t} Σ_{e=1}^{k_p} f p e`
    ((A) with `g` killing the wrong supports).
(1) The summand of `Fs` for `d` with support `t` is `(∏_{p∈t} p^{k_p-e_p}) ∏_{p ∉ t} s_p`, so the
    `ω(d) ≥ 2` sum is `Σ_{t ⊆ P, |t| ≥ 2} (∏_{t} M_p) ∏_{P \ t} s_p` (`Σ_{e=1}^k p^{k-e} = M_p`).
(2) `∏_p (s_p + M_p) = Σ_{t ⊆ P} (∏_t M_p) ∏_{P\t} s_p`; the `|t| ≤ 1` part is
    `∏ s_p + Σ_p M_p ∏_{q ≠ p} s_q`.
-/

namespace Erdos7

open Finset

/-- (A) Divisor sums of "exponent products" factor over the primes. -/
theorem sum_divisors_prod_factorization (g : ℕ → ℕ → ℤ) :
    ∀ n : ℕ, n ≠ 0 → ∑ d ∈ n.divisors, ∏ p ∈ n.primeFactors, g p (d.factorization p) =
      ∏ p ∈ n.primeFactors, ∑ e ∈ range (n.factorization p + 1), g p e := by
  intro n
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    intro _
    rw [Nat.divisors_prime_pow hp, Nat.primeFactors_prime_pow hk.ne' hp, Finset.sum_map]
    simp [hp.factorization_pow]
  | zero => intro h; exact absurd rfl h
  | one => intro _; simp
  | coprime a b ha hb hab iha ihb =>
    intro _
    have ha0 : a ≠ 0 := by omega
    have hb0 : b ≠ 0 := by omega
    -- primes of `a` do not divide `b` and conversely
    have nab : ∀ p ∈ a.primeFactors, ∀ x, x ∣ b → x.factorization p = 0 := by
      intro p hp x hx
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpx
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) (hpx.trans hx)
      rw [Nat.Coprime.gcd_eq_one hab] at h1
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1
    have nba : ∀ p ∈ b.primeFactors, ∀ x, x ∣ a → x.factorization p = 0 := by
      intro p hp x hx
      apply Nat.factorization_eq_zero_of_not_dvd
      intro hpx
      have h1 : p ∣ Nat.gcd a b := Nat.dvd_gcd (hpx.trans hx) (Nat.dvd_of_mem_primeFactors hp)
      rw [Nat.Coprime.gcd_eq_one hab] at h1
      exact (Nat.prime_of_mem_primeFactors hp).not_dvd_one h1
    rw [Nat.Coprime.primeFactors_mul hab, Finset.prod_union hab.disjoint_primeFactors]
    have hA : ∏ p ∈ a.primeFactors, ∑ e ∈ range ((a * b).factorization p + 1), g p e =
        ∏ p ∈ a.primeFactors, ∑ e ∈ range (a.factorization p + 1), g p e := by
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, nab p hp b dvd_rfl, add_zero]
    have hB : ∏ p ∈ b.primeFactors, ∑ e ∈ range ((a * b).factorization p + 1), g p e =
        ∏ p ∈ b.primeFactors, ∑ e ∈ range (b.factorization p + 1), g p e := by
      refine prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply, nba p hp a dvd_rfl, zero_add]
    rw [hA, hB, ← iha ha0, ← ihb hb0, Finset.sum_mul_sum, Nat.Coprime.divisors_mul hab,
      Finset.sum_map]
    change ∑ x ∈ (a.divisors ×ˢ b.divisors).attach,
        (fun y : ℕ × ℕ => ∏ p ∈ a.primeFactors ∪ b.primeFactors,
          g p ((y.1 * y.2).factorization p)) x.val = _
    rw [Finset.sum_attach (a.divisors ×ˢ b.divisors)
      (fun y : ℕ × ℕ => ∏ p ∈ a.primeFactors ∪ b.primeFactors, g p ((y.1 * y.2).factorization p)),
      Finset.sum_product]
    refine sum_congr rfl fun d1 hd1 => sum_congr rfl fun d2 hd2 => ?_
    have hd1a : d1 ∣ a := Nat.dvd_of_mem_divisors hd1
    have hd2b : d2 ∣ b := Nat.dvd_of_mem_divisors hd2
    have hd10 : d1 ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd1)
    have hd20 : d2 ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd2)
    rw [Finset.prod_union hab.disjoint_primeFactors]
    congr 1
    · refine prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul hd10 hd20, Finsupp.add_apply, nab p hp d2 hd2b, add_zero]
    · refine prod_congr rfl fun p hp => ?_
      rw [Nat.factorization_mul hd10 hd20, Finsupp.add_apply, nba p hp d1 hd1a, zero_add]

/-- (C) Fibre of the divisor sum over a fixed prime support `t ⊆ primeFactors Q`. -/
theorem sum_divisors_support_eq (Q : ℕ) (hQ : Q ≠ 0) (t : Finset ℕ) (ht : t ⊆ Q.primeFactors)
    (f : ℕ → ℕ → ℤ) :
    ∑ d ∈ Q.divisors.filter (fun d => d.primeFactors = t), ∏ p ∈ t, f p (d.factorization p) =
      ∏ p ∈ t, ∑ e ∈ range (Q.factorization p), f p (e + 1) := by
  classical
  set g : ℕ → ℕ → ℤ := fun p e =>
    if p ∈ t then (if e = 0 then 0 else f p e) else (if e = 0 then 1 else 0) with hg
  have hA := sum_divisors_prod_factorization g Q hQ
  have hR : ∀ p ∈ Q.primeFactors, ∑ e ∈ range (Q.factorization p + 1), g p e =
      if p ∈ t then ∑ e ∈ range (Q.factorization p), f p (e + 1) else 1 := by
    intro p _
    rw [Finset.sum_range_succ']
    by_cases hpt : p ∈ t <;> simp [hg, hpt]
  rw [prod_congr rfl hR, prod_ite_mem, Finset.inter_eq_right.mpr ht] at hA
  rw [← hA, Finset.sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have hdQ : d.primeFactors ⊆ Q.primeFactors :=
    Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd) hQ
  have hmem : ∀ p, p ∈ d.primeFactors ↔ d.factorization p ≠ 0 := by
    intro p; rw [← Nat.support_factorization, Finsupp.mem_support_iff]
  split_ifs with hdt
  · rw [← Finset.prod_subset ht (fun p _ hpt => by
        have h0 : d.factorization p = 0 := by
          by_contra h
          exact hpt (by rw [← hdt]; exact (hmem p).mpr h)
        simp [hg, hpt, h0])]
    refine prod_congr rfl fun p hpt => ?_
    have h0 : d.factorization p ≠ 0 := (hmem p).mp (by rw [hdt]; exact hpt)
    simp [hg, hpt, h0]
  · symm
    by_cases hsub : t ⊆ d.primeFactors
    · have hns : ¬ d.primeFactors ⊆ t := fun h => hdt (Finset.Subset.antisymm h hsub)
      obtain ⟨p, hpd, hpt⟩ := Finset.not_subset.mp hns
      refine Finset.prod_eq_zero (hdQ hpd) ?_
      have h0 : d.factorization p ≠ 0 := (hmem p).mp hpd
      simp [hg, hpt, h0]
    · obtain ⟨p, hpt, hpd⟩ := Finset.not_subset.mp hsub
      have h0 : d.factorization p = 0 := by
        by_contra h
        exact hpd ((hmem p).mpr h)
      refine Finset.prod_eq_zero (ht hpt) ?_
      simp [hg, hpt, h0]

/-- `M_p = Σ_{e=1}^{k_p} p^{k_p - e}` (geometric sum), for `p ≥ 2`. -/
theorem Mp_eq_sum (Q p : ℕ) (hp : 2 ≤ p) :
    ((Mp Q p : ℕ) : ℤ) =
      ∑ e ∈ range (Q.factorization p), (((p ^ (Q.factorization p - (e + 1))) : ℕ) : ℤ) := by
  unfold Mp
  rw [← Nat.geomSum_eq hp, ← Finset.sum_range_reflect, Nat.cast_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [show Q.factorization p - 1 - e = Q.factorization p - (e + 1) by omega]

/-- (1) The `ω(d) ≥ 2` part of `Fs`, grouped by prime support. -/
theorem Fs_sum_eq_powerset (Q : ℕ) (hQ : 0 < Q) (s : ℕ → ℕ) :
    ∑ d ∈ (D Q).filter (fun d => 2 ≤ d.primeFactors.card),
      (∏ p ∈ d.primeFactors, ((p ^ (Q.factorization p - d.factorization p) : ℕ) : ℤ)) *
        ∏ p ∈ Q.primeFactors.filter (fun p => ¬ p ∣ d), (s p : ℤ) =
      ∑ t ∈ Q.primeFactors.powerset.filter (fun t => 2 ≤ t.card),
        (∏ p ∈ t, (Mp Q p : ℤ)) * ∏ p ∈ Q.primeFactors \ t, (s p : ℤ) := by
  classical
  have hQ0 : Q ≠ 0 := hQ.ne'
  have hdom : (D Q).filter (fun d => 2 ≤ d.primeFactors.card) =
      Q.divisors.filter (fun d => 2 ≤ d.primeFactors.card) := by
    unfold D
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun d hd => ?_
    constructor
    · exact fun h => h.2
    · intro h
      refine ⟨?_, h⟩
      by_contra h1
      have hd1 : d = 1 := by have := Nat.pos_of_mem_divisors hd; omega
      rw [hd1, Nat.primeFactors_one] at h
      simp at h
  have hmaps : ∀ d ∈ Q.divisors.filter (fun d => 2 ≤ d.primeFactors.card),
      d.primeFactors ∈ Q.primeFactors.powerset.filter (fun t => 2 ≤ t.card) := by
    intro d hd
    rw [mem_filter] at hd ⊢
    exact ⟨mem_powerset.mpr (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hd.1) hQ0), hd.2⟩
  rw [hdom, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun t ht => ?_
  rw [mem_filter, mem_powerset] at ht
  rw [Finset.filter_filter]
  have hfil : (Q.divisors.filter fun d => 2 ≤ d.primeFactors.card ∧ d.primeFactors = t) =
      Q.divisors.filter (fun d => d.primeFactors = t) :=
    Finset.filter_congr fun d _ => ⟨fun h => h.2, fun h => ⟨h ▸ ht.2, h⟩⟩
  rw [hfil]
  have hM : (∏ p ∈ t, (Mp Q p : ℤ)) = ∏ p ∈ t, ∑ e ∈ range (Q.factorization p),
      (((p ^ (Q.factorization p - (e + 1))) : ℕ) : ℤ) :=
    prod_congr rfl fun p hp => Mp_eq_sum Q p (Nat.prime_of_mem_primeFactors (ht.1 hp)).two_le
  rw [hM, ← sum_divisors_support_eq Q hQ0 t ht.1
    (fun p e => (((p ^ (Q.factorization p - e)) : ℕ) : ℤ)), Finset.sum_mul]
  refine sum_congr rfl fun d hd => ?_
  rw [mem_filter] at hd
  have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_mem_divisors hd.1)
  have hfil2 : Q.primeFactors.filter (fun p => ¬ p ∣ d) = Q.primeFactors \ t := by
    ext p
    simp only [mem_filter, mem_sdiff]
    constructor
    · rintro ⟨hp, hpd⟩
      exact ⟨hp, fun hpt => hpd (Nat.dvd_of_mem_primeFactors (by rw [hd.2]; exact hpt))⟩
    · rintro ⟨hp, hpt⟩
      refine ⟨hp, fun hpd => hpt ?_⟩
      rw [← hd.2]
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp, hpd, hd0⟩
  rw [hfil2, hd.2]

/-- (2) Expansion of `∏ (s_p + M_p)` over subsets, split at `|t| ≥ 2`. -/
theorem prod_add_split (P : Finset ℕ) (s M : ℕ → ℤ) :
    ∏ p ∈ P, (s p + M p) =
      ∑ t ∈ P.powerset.filter (fun t => 2 ≤ t.card), (∏ p ∈ t, M p) * ∏ p ∈ P \ t, s p
        + ∏ p ∈ P, s p + ∑ p ∈ P, M p * ∏ q ∈ P.erase p, s q := by
  classical
  rw [show (∏ p ∈ P, (s p + M p)) = ∏ p ∈ P, (M p + s p) from
      prod_congr rfl (fun _ _ => add_comm _ _),
    Finset.prod_add, ← Finset.sum_filter_add_sum_filter_not _ (fun t => 2 ≤ t.card), add_assoc]
  congr 1
  have hset : P.powerset.filter (fun t => ¬ 2 ≤ t.card) =
      insert ∅ (P.map ⟨fun p => {p}, Finset.singleton_injective⟩) := by
    ext t
    simp only [mem_filter, mem_powerset, mem_insert, mem_map, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hts, hcard⟩
      rcases Nat.lt_or_ge t.card 1 with h | h
      · left
        have h0 : t.card = 0 := by omega
        exact Finset.card_eq_zero.mp h0
      · right
        have h1 : t.card = 1 := by omega
        obtain ⟨p, rfl⟩ := Finset.card_eq_one.mp h1
        exact ⟨p, hts (mem_singleton_self p), rfl⟩
    · rintro (rfl | ⟨p, hp, rfl⟩)
      · simp
      · simp [hp]
  rw [hset, Finset.sum_insert (by simp), Finset.sum_map]
  simp [Finset.sdiff_singleton_eq_erase]

/-- Closed form: `F(s) = Q - 2∏_p s_p + ∏_p (s_p + M_p) - Σ_p M_p ∏_{q ≠ p} s_q`.
Source: `experiments/l3_proof_sketch.md` §3c (Lemma 5). -/
theorem Fcorner_closed (Q : ℕ) (hQ : 0 < Q) (s : ℕ → ℕ) :
    Fs Q s = (Q : ℤ) - 2 * ∏ p ∈ Q.primeFactors, (s p : ℤ)
      + ∏ p ∈ Q.primeFactors, ((s p : ℤ) + Mp Q p)
      - ∑ p ∈ Q.primeFactors, (Mp Q p : ℤ) * ∏ q ∈ Q.primeFactors.erase p, (s q : ℤ) := by
  unfold Fs
  rw [Fs_sum_eq_powerset Q hQ s, prod_add_split Q.primeFactors (fun p => (s p : ℤ))
    (fun p => (Mp Q p : ℤ))]
  ring

/-! ## Sanity check (compiled `#eval`, 2026-11-30)

Both sides of `Fcorner_closed` evaluated with `#eval` (scratch copy of this file):
* `Fs 45 (fun _ => 1) = 48`, closed form `45 - 2·1 + (1+4)(1+1) - (4·1 + 1·1) = 48`
  (`M_3 = 4`, `M_5 = 1`; the `ω ≥ 2` divisors are `15 ↦ 3` and `45 ↦ 1`).
* `Fs 675675 (fun p => p + 1) = 823071` on both sides.

`#print axioms Fcorner_closed`: `[propext, Classical.choice, Quot.sound]`.
-/

end Erdos7
