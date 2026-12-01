import Erdos7.Defs
import Erdos7.Corner
import Erdos7.Algebra

/-!
# Erdős #7: `|U| ≥ Q - T_köşe(Q)` from the union bound

* `Fs_le_Tkose`: the multi-affine `F` (`Fs`) is at most `T_köşe(Q)` on the whole box
  `∏_p [K_p, p^{k_p}]`.
* `card_U_ge_of_union`: `|U(Q, a)| ≥ Q - T_köşe(Q)`, given the union bound `union_le_Fs`
  (proved in `Union.lean` as `union_le_Fs_proof`; its exact statement is the hypothesis `hU`).

Source: `experiments/l3_proof_sketch.md` §3c (köşe sertifikası), `experiments/a1_eleme.md`.

## Paper sketch

(a) `Fs Q s` only reads `s` on `Q.primeFactors` (`Fs_congr`).
(b) Every product in `Fs` contains the factor `s p` at most once, so
    `v ↦ Fs Q (update s p v)` is affine: `f v = f 0 + v (f 1 - f 0)` (`Fs_update`).
(c) An affine `f` on `[lo, hi]` is bounded by `max (f lo) (f hi)` (`aff_le_of_ends`).
(d) Induction on a finset `T ⊆ ℕ`: if `s` is in the box and every coordinate `p ∉ T` is a corner
    value (`K_p` or `p^{k_p}`), then `Fs Q s ≤ T_köşe`.  For `T = ∅`, `s` agrees on the prime
    factors with the corner `c = {p | s p = K_p}`, so `Fs Q s = Fcorner Q c ≤ T_köşe`
    (`le_sup'`).  Step `insert p T`: move coordinate `p` to both ends with (b), (c).
    Take `T = Q.primeFactors`.
(e) `|covered| + |U| = Q`, `|covered| ≤ F(s(a))` (hypothesis) and `s(a)` is in the box
    (`towerRest_bounds`), so `|U| ≥ Q - F(s(a)) ≥ Q - T_köşe`.
-/

namespace Erdos7

open Finset

/-- (a) `Fs Q s` depends only on the values of `s` on `Q.primeFactors`. -/
theorem Fs_congr (Q : ℕ) (s s' : ℕ → ℕ) (h : ∀ p ∈ Q.primeFactors, s p = s' p) :
    Fs Q s = Fs Q s' := by
  unfold Fs
  congr 1
  · congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [h p hp]
  · refine Finset.sum_congr rfl fun d _ => ?_
    congr 1
    exact Finset.prod_congr rfl fun p hp => by rw [h p (Finset.mem_filter.mp hp).1]

/-- A product over `S` of an updated function is affine in the new value. -/
theorem prod_update_aff (S : Finset ℕ) (s : ℕ → ℕ) (p v : ℕ) :
    ∏ q ∈ S, ((Function.update s p v q : ℕ) : ℤ) =
      (if p ∈ S then 0 else ∏ q ∈ S, (s q : ℤ)) +
        (v : ℤ) * (if p ∈ S then ∏ q ∈ S.erase p, (s q : ℤ) else 0) := by
  by_cases hp : p ∈ S
  · rw [if_pos hp, if_pos hp, zero_add, ← Finset.mul_prod_erase S _ hp, Function.update_self]
    congr 1
    exact Finset.prod_congr rfl fun q hq => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hq)]
  · rw [if_neg hp, if_neg hp, mul_zero, add_zero]
    exact Finset.prod_congr rfl fun q hq => by
      rw [Function.update_of_ne (fun h : q = p => hp (h ▸ hq))]

/-- Pulling an affine summand apart. -/
theorem sum_aff (E : Finset ℕ) (c a b : ℕ → ℤ) (w : ℤ) :
    ∑ d ∈ E, c d * (a d + w * b d) = ∑ d ∈ E, c d * a d + w * ∑ d ∈ E, c d * b d := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun d _ => by ring

/-- (b) `v ↦ Fs Q (update s p v)` is affine. -/
theorem Fs_update (Q : ℕ) (s : ℕ → ℕ) (p : ℕ) (v : ℕ) :
    Fs Q (Function.update s p v) = Fs Q (Function.update s p 0) +
      (v : ℤ) * (Fs Q (Function.update s p 1) - Fs Q (Function.update s p 0)) := by
  unfold Fs
  simp only [prod_update_aff]
  rw [sum_aff, sum_aff, sum_aff]
  push_cast
  ring

/-- (c) An integer affine function on `[lo, hi]` is bounded by its values at the ends. -/
theorem aff_le_of_ends (f : ℕ → ℤ) (hf : ∀ v, f v = f 0 + (v : ℤ) * (f 1 - f 0))
    (lo hi v : ℕ) (h1 : lo ≤ v) (h2 : v ≤ hi) (T : ℤ) (hlo : f lo ≤ T) (hhi : f hi ≤ T) :
    f v ≤ T := by
  have e1 := hf v
  have e2 := hf lo
  have e3 := hf hi
  have h1' : (lo : ℤ) ≤ v := by exact_mod_cast h1
  have h2' : (v : ℤ) ≤ hi := by exact_mod_cast h2
  rcases le_total 0 (f 1 - f 0) with hB | hB
  · nlinarith [mul_nonneg (sub_nonneg.mpr h2') hB]
  · nlinarith [mul_nonneg (sub_nonneg.mpr h1') (neg_nonneg.mpr hB)]

/-- Box maximum of the multi-affine `F` at a corner: `F(s) ≤ T_köşe(Q)` on the box
`∏_p [K_p, p^{k_p}]`. -/
theorem Fs_le_Tkose (Q : ℕ) (hQ : 0 < Q) (s : ℕ → ℕ)
    (hs : ∀ p ∈ Q.primeFactors, Kp Q p ≤ s p ∧ s p ≤ p ^ Q.factorization p) :
    Fs Q s ≤ Tkose Q := by
  classical
  have hKle : ∀ p, Kp Q p ≤ p ^ Q.factorization p := fun p => by unfold Kp; exact Nat.sub_le _ _
  have key : ∀ T : Finset ℕ, ∀ s : ℕ → ℕ,
      (∀ p ∈ Q.primeFactors, Kp Q p ≤ s p ∧ s p ≤ p ^ Q.factorization p) →
      (∀ p ∈ Q.primeFactors, p ∉ T → s p = Kp Q p ∨ s p = p ^ Q.factorization p) →
      Fs Q s ≤ Tkose Q := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro s _ hc
      have hcongr : Fs Q s = Fcorner Q (Q.primeFactors.filter (fun p => s p = Kp Q p)) := by
        unfold Fcorner
        apply Fs_congr
        intro p hp
        by_cases h : s p = Kp Q p
        · rw [if_pos (Finset.mem_filter.mpr ⟨hp, h⟩)]
          exact h
        · rw [if_neg (show p ∉ Q.primeFactors.filter (fun p => s p = Kp Q p) from
            fun hm => h (Finset.mem_filter.mp hm).2)]
          exact (hc p hp (Finset.notMem_empty p)).resolve_left h
      rw [hcongr]
      unfold Tkose
      exact Finset.le_sup' (Fcorner Q) (Finset.mem_powerset.mpr (Finset.filter_subset _ _))
    | insert p T hpT ih =>
      intro s hb hc
      by_cases hpQ : p ∈ Q.primeFactors
      · have hs_eq : Fs Q s = Fs Q (Function.update s p (s p)) := by
          rw [Function.update_eq_self]
        rw [hs_eq]
        refine aff_le_of_ends (fun v => Fs Q (Function.update s p v)) (Fs_update Q s p)
          (Kp Q p) (p ^ Q.factorization p) (s p) (hb p hpQ).1 (hb p hpQ).2 _ ?_ ?_
        · apply ih
          · intro q hq
            by_cases hqp : q = p
            · subst hqp
              rw [Function.update_self]
              exact ⟨le_refl _, hKle q⟩
            · rw [Function.update_of_ne hqp]
              exact hb q hq
          · intro q hq hqT
            by_cases hqp : q = p
            · subst hqp
              left
              rw [Function.update_self]
            · rw [Function.update_of_ne hqp]
              exact hc q hq (by rw [Finset.mem_insert]; rintro (h | h) <;> [exact hqp h; exact hqT h])
        · apply ih
          · intro q hq
            by_cases hqp : q = p
            · subst hqp
              rw [Function.update_self]
              exact ⟨hKle q, le_refl _⟩
            · rw [Function.update_of_ne hqp]
              exact hb q hq
          · intro q hq hqT
            by_cases hqp : q = p
            · subst hqp
              right
              rw [Function.update_self]
            · rw [Function.update_of_ne hqp]
              exact hc q hq (by rw [Finset.mem_insert]; rintro (h | h) <;> [exact hqp h; exact hqT h])
      · apply ih s hb
        intro q hq hqT
        refine hc q hq ?_
        rw [Finset.mem_insert]
        rintro (h | h)
        · exact hpQ (h ▸ hq)
        · exact hqT h
  exact key Q.primeFactors s hs (fun p hp hpn => absurd hp hpn)

/-- `|U(Q, a)| ≥ Q - T_köşe(Q)`, given the union bound (`hU` is exactly `union_le_Fs`). -/
theorem card_U_ge_of_union (Q : ℕ) (hQ : 0 < Q) (a : ℕ → ℤ)
    (hU : (((Finset.range Q).filter (fun y : ℕ => ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)])).card : ℤ)
      ≤ Fs Q (fun p => towerRest Q p a)) :
    (Q : ℤ) - Tkose Q ≤ (U Q a).card := by
  classical
  have hF := Fs_le_Tkose Q hQ (fun p => towerRest Q p a)
    (fun p hp => towerRest_bounds Q p (Nat.prime_of_mem_primeFactors hp) a)
  have hcard := Finset.card_filter_add_card_filter_not (s := Finset.range Q)
    (fun y : ℕ => ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)])
  have hneg : (Finset.range Q).filter
      (fun y : ℕ => ¬ ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)]) = U Q a := by
    unfold U
    refine Finset.filter_congr fun y _ => ?_
    simp only [not_exists, not_and]
  rw [hneg, Finset.card_range] at hcard
  have hcard' : (((Finset.range Q).filter
      (fun y : ℕ => ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)])).card : ℤ) + (U Q a).card = Q := by
    exact_mod_cast hcard
  linarith

#print axioms Fs_le_Tkose
#print axioms card_U_ge_of_union

end Erdos7
