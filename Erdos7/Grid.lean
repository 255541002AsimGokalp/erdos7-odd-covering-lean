import Erdos7.Defs
import Erdos7.Fiber

/-!
# Erdős #7: the grid lemma (Lemma 2', two-prime fiber)

`Q = p q Q'` with `p ≠ q` primes, `p, q ∤ Q'`.  If a `Q`-system covers `ℤ` and `y ∈ U Q' a`,
then `(p - R)(q - C) ≤ M`, where `R`, `C`, `M` count the divisors `e ∣ Q'` (`e = 1` included)
with `y ≡ a(p e)`, `y ≡ a(q e)`, `y ≡ a(p q e) (mod e)` respectively.

Source: `experiments/a2_eleme.md` (Lemma 2', ızgara), `experiments/a2_fiber.py`.

## Paper sketch

Fiber points `x(i, j) = y + (i q + j p) Q'`, `i < p`, `j < q`; all `≡ y (mod Q')`,
`x(i, j) ≡ y + i (q Q') (mod p)` (row `i`), `x(i, j) ≡ y + j (p Q') (mod q)` (column `j`).
Each `x(i, j)` lies in a class `a d (mod d)`, `d ∈ D (p q Q')`; by `grid_cases`, `d` is
`e`, `p e`, `q e` or `p q e` with `e ∣ Q'`.  `d = e ∣ Q'` contradicts `y ∈ U`.
`d = p e`: `e` is counted in `R` and row `i` is "hit" (`i ∈ R0`); `i ↦ e` is injective on `R0`
(`grid_inj`: `q Q'` is a unit mod `p`), so `|R0| ≤ R`.  Likewise `|C0| ≤ C`.  For `(i, j)` in
`(range p \ R0) × (range q \ C0)` the class must be `p q e` with `e` counted in `M`, and
`(i, j) ↦ e` is injective (reduce mod `p` and mod `q`).  Hence
`(p - R)(q - C) ≤ (p - |R0|)(q - |C0|) = |(range p \ R0) × (range q \ C0)| ≤ M`.
-/

namespace Erdos7

/-- Cancellation along a fiber: `y + i m ≡ y + i' m (mod p)`, `p ∤ m`, `i, i' < p` ⟹ `i = i'`. -/
theorem grid_inj {p m : ℕ} (hp : p.Prime) (hm : ¬ p ∣ m) {y : ℤ} {i i' : ℕ} (hi : i < p)
    (hi' : i' < p) (h : y + (i : ℤ) * (m : ℤ) ≡ y + (i' : ℤ) * (m : ℤ) [ZMOD (p : ℤ)]) :
    i = i' := by
  have h4 : ((i * m : ℕ) : ℤ) ≡ ((i' * m : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
    push_cast
    exact Int.ModEq.add_left_cancel' y h
  have h5 : i * m ≡ i' * m [MOD p] := Int.natCast_modEq_iff.mp h4
  have hcop : Nat.gcd p m = 1 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hm
  have h6 : i ≡ i' [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop h5
  unfold Nat.ModEq at h6
  rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h6

/-- Shape of a divisor of `p q Q'` (`p ≠ q` primes): `e`, `p e`, `q e` or `p q e`, `e ∣ Q'`. -/
theorem grid_cases {p q Q' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {d : ℕ}
    (hd : d ∣ p * q * Q') :
    d ∣ Q' ∨ (∃ e, e ∣ Q' ∧ d = p * e) ∨ (∃ e, e ∣ Q' ∧ d = q * e) ∨
      (∃ e, e ∣ Q' ∧ d = p * q * e) := by
  have hcpq : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
  by_cases hpd : p ∣ d <;> by_cases hqd : q ∣ d
  · obtain ⟨e, rfl⟩ := Nat.Coprime.mul_dvd_of_dvd_of_dvd hcpq hpd hqd
    right; right; right
    exact ⟨e, Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos hp.pos hq.pos) hd, rfl⟩
  · obtain ⟨e, rfl⟩ := hpd
    right; left
    have h1 : e ∣ q * Q' := by
      have : p * e ∣ p * (q * Q') := by rwa [← mul_assoc]
      exact Nat.dvd_of_mul_dvd_mul_left hp.pos this
    have hqe : ¬ q ∣ e := fun h => hqd (Dvd.dvd.mul_left h p)
    have hce : Nat.Coprime e q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqe).symm
    exact ⟨e, hce.dvd_of_dvd_mul_left h1, rfl⟩
  · obtain ⟨e, rfl⟩ := hqd
    right; right; left
    have h1 : e ∣ p * Q' := by
      have : q * e ∣ q * (p * Q') := by
        have h' : p * q * Q' = q * (p * Q') := by ring
        rwa [h'] at hd
      exact Nat.dvd_of_mul_dvd_mul_left hq.pos this
    have hpe : ¬ p ∣ e := fun h => hpd (Dvd.dvd.mul_left h q)
    have hce : Nat.Coprime e p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpe).symm
    exact ⟨e, hce.dvd_of_dvd_mul_left h1, rfl⟩
  · left
    have hdp : Nat.Coprime d p := ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd).symm
    have hdq : Nat.Coprime d q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hqd).symm
    have h1 : d ∣ q * Q' := hdp.dvd_of_dvd_mul_left (by rwa [← mul_assoc])
    exact hdq.dvd_of_dvd_mul_left h1

/-- Lemma 2' (grid): `(p - R)(q - C) ≤ M` for every `y ∈ U Q' a` of a covering `p q Q'`-system. -/
theorem grid_ge_proof {p q Q' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpQ : ¬ p ∣ Q')
    (hqQ : ¬ q ∣ Q') {a : ℕ → ℤ} (hcov : DivCover (p * q * Q') a) {y : ℕ} (hy : y ∈ U Q' a) :
    (p - (Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (p * e) [ZMOD (e : ℤ)])).card) *
      (q - (Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (q * e) [ZMOD (e : ℤ)])).card) ≤
      (Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (p * q * e) [ZMOD (e : ℤ)])).card := by
  classical
  set FR := Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (p * e) [ZMOD (e : ℤ)]) with hFR
  set FC := Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (q * e) [ZMOD (e : ℤ)]) with hFC
  set FM := Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (p * q * e) [ZMOD (e : ℤ)]) with hFM
  have hQ0 : Q' ≠ 0 := by
    rintro rfl
    exact hpQ (dvd_zero p)
  have hyU := (Finset.mem_filter.mp hy).2
  have hpq' : ¬ p ∣ q := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp h)
  have hqp' : ¬ q ∣ p := fun h => hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp h).symm
  have hpm : ¬ p ∣ q * Q' := fun h => (hp.dvd_mul.mp h).elim hpq' hpQ
  have hqm : ¬ q ∣ p * Q' := fun h => (hq.dvd_mul.mp h).elim hqp' hqQ
  -- fiber points
  let x : ℕ → ℕ → ℤ := fun i j => (y : ℤ) + ((i : ℤ) * q + (j : ℤ) * p) * Q'
  have hxy : ∀ i j, x i j ≡ y [ZMOD (Q' : ℤ)] := fun i j =>
    Int.modEq_iff_dvd.mpr ⟨-((i : ℤ) * q + (j : ℤ) * p), by simp only [x]; ring⟩
  have hrow : ∀ i j, x i j ≡ (y : ℤ) + (i : ℤ) * ((q * Q' : ℕ) : ℤ) [ZMOD (p : ℤ)] :=
    fun i j => Int.modEq_iff_dvd.mpr ⟨-((j : ℤ) * Q'), by simp only [x]; push_cast; ring⟩
  have hcol : ∀ i j, x i j ≡ (y : ℤ) + (j : ℤ) * ((p * Q' : ℕ) : ℤ) [ZMOD (q : ℤ)] :=
    fun i j => Int.modEq_iff_dvd.mpr ⟨-((i : ℤ) * Q'), by simp only [x]; push_cast; ring⟩
  -- the class covering `x i j`
  have hcls : ∀ i j, (∃ e ∈ FR, x i j ≡ a (p * e) [ZMOD (p : ℤ)]) ∨
      (∃ e ∈ FC, x i j ≡ a (q * e) [ZMOD (q : ℤ)]) ∨
      (∃ e ∈ FM, x i j ≡ a (p * q * e) [ZMOD ((p : ℤ) * q)]) := by
    intro i j
    obtain ⟨d, hd, hx⟩ := hcov (x i j)
    simp only [D, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdQ, -⟩, hd1⟩ := hd
    rcases grid_cases hp hq hpq hdQ with hdQ' | ⟨e, heQ, rfl⟩ | ⟨e, heQ, rfl⟩ | ⟨e, heQ, rfl⟩
    · exfalso
      apply hyU d
      · simp only [D, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hdQ', hQ0⟩, hd1⟩
      · exact (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdQ') (hxy i j)).symm.trans hx
    · left
      push_cast at hx
      refine ⟨e, ?_, Int.ModEq.of_mul_right (e : ℤ) hx⟩
      rw [hFR, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨heQ, hQ0⟩, (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr heQ) (hxy i j)).symm.trans
        (Int.ModEq.of_mul_left (p : ℤ) hx)⟩
    · right; left
      push_cast at hx
      refine ⟨e, ?_, Int.ModEq.of_mul_right (e : ℤ) hx⟩
      rw [hFC, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨heQ, hQ0⟩, (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr heQ) (hxy i j)).symm.trans
        (Int.ModEq.of_mul_left (q : ℤ) hx)⟩
    · right; right
      push_cast at hx
      refine ⟨e, ?_, Int.ModEq.of_mul_right (e : ℤ) hx⟩
      rw [hFM, Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨heQ, hQ0⟩, (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr heQ) (hxy i j)).symm.trans
        (Int.ModEq.of_mul_left ((p : ℤ) * q) hx)⟩
  -- hit rows / columns
  let R0 := (Finset.range p).filter (fun i : ℕ =>
    ∃ e ∈ FR, (y : ℤ) + (i : ℤ) * ((q * Q' : ℕ) : ℤ) ≡ a (p * e) [ZMOD (p : ℤ)])
  let C0 := (Finset.range q).filter (fun j : ℕ =>
    ∃ e ∈ FC, (y : ℤ) + (j : ℤ) * ((p * Q' : ℕ) : ℤ) ≡ a (q * e) [ZMOD (q : ℤ)])
  have hR0 : R0.card ≤ FR.card := by
    have hex : ∀ i ∈ R0,
        ∃ e ∈ FR, (y : ℤ) + (i : ℤ) * ((q * Q' : ℕ) : ℤ) ≡ a (p * e) [ZMOD (p : ℤ)] :=
      fun i hi => (Finset.mem_filter.mp hi).2
    choose! f hf hf' using hex
    apply Finset.card_le_card_of_injOn f
    · intro i hi
      exact Finset.mem_coe.mpr (hf i (Finset.mem_coe.mp hi))
    · intro i hi i' hi' hii
      have hi0 := Finset.mem_coe.mp hi
      have hi0' := Finset.mem_coe.mp hi'
      have h1 := hf' i hi0
      have h2 := hf' i' hi0'
      rw [hii] at h1
      exact grid_inj hp hpm (Finset.mem_range.mp (Finset.mem_filter.mp hi0).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hi0').1) (h1.trans h2.symm)
  have hC0 : C0.card ≤ FC.card := by
    have hex : ∀ j ∈ C0,
        ∃ e ∈ FC, (y : ℤ) + (j : ℤ) * ((p * Q' : ℕ) : ℤ) ≡ a (q * e) [ZMOD (q : ℤ)] :=
      fun j hj => (Finset.mem_filter.mp hj).2
    choose! f hf hf' using hex
    apply Finset.card_le_card_of_injOn f
    · intro j hj
      exact Finset.mem_coe.mpr (hf j (Finset.mem_coe.mp hj))
    · intro j hj j' hj' hjj
      have hj0 := Finset.mem_coe.mp hj
      have hj0' := Finset.mem_coe.mp hj'
      have h1 := hf' j hj0
      have h2 := hf' j' hj0'
      rw [hjj] at h1
      exact grid_inj hq hqm (Finset.mem_range.mp (Finset.mem_filter.mp hj0).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hj0').1) (h1.trans h2.symm)
  -- free rows × free columns inject into `FM`
  have hprod : ((Finset.range p \ R0) ×ˢ (Finset.range q \ C0)).card ≤ FM.card := by
    have key : ∀ ij ∈ (Finset.range p \ R0) ×ˢ (Finset.range q \ C0),
        ∃ e ∈ FM, x ij.1 ij.2 ≡ a (p * q * e) [ZMOD ((p : ℤ) * q)] := by
      intro ij hij
      rw [Finset.mem_product, Finset.mem_sdiff, Finset.mem_sdiff] at hij
      obtain ⟨⟨hi, hiR⟩, ⟨hj, hjC⟩⟩ := hij
      rcases hcls ij.1 ij.2 with ⟨e, he, hx⟩ | ⟨e, he, hx⟩ | h
      · exact (hiR (Finset.mem_filter.mpr ⟨hi, e, he, (hrow ij.1 ij.2).symm.trans hx⟩)).elim
      · exact (hjC (Finset.mem_filter.mpr ⟨hj, e, he, (hcol ij.1 ij.2).symm.trans hx⟩)).elim
      · exact h
    choose! g hg hg' using key
    apply Finset.card_le_card_of_injOn g
    · intro ij hij
      exact Finset.mem_coe.mpr (hg ij (Finset.mem_coe.mp hij))
    · intro ij hij ij' hij' hgg
      have hij0 := Finset.mem_coe.mp hij
      have hij0' := Finset.mem_coe.mp hij'
      have h1 := hg' ij hij0
      have h2 := hg' ij' hij0'
      rw [hgg] at h1
      have h3 : x ij.1 ij.2 ≡ x ij'.1 ij'.2 [ZMOD ((p : ℤ) * q)] := h1.trans h2.symm
      rw [Finset.mem_product, Finset.mem_sdiff, Finset.mem_sdiff, Finset.mem_range,
        Finset.mem_range] at hij0 hij0'
      have hi : ij.1 = ij'.1 := grid_inj hp hpm hij0.1.1 hij0'.1.1
        ((hrow ij.1 ij.2).symm.trans ((Int.ModEq.of_mul_right (q : ℤ) h3).trans (hrow ij'.1 ij'.2)))
      have hj : ij.2 = ij'.2 := grid_inj hq hqm hij0.2.1 hij0'.2.1
        ((hcol ij.1 ij.2).symm.trans ((Int.ModEq.of_mul_left (p : ℤ) h3).trans (hcol ij'.1 ij'.2)))
      exact Prod.ext hi hj
  have hRsub : R0 ⊆ Finset.range p := Finset.filter_subset _ _
  have hCsub : C0 ⊆ Finset.range q := Finset.filter_subset _ _
  rw [Finset.card_product, Finset.card_sdiff_of_subset hRsub, Finset.card_sdiff_of_subset hCsub,
    Finset.card_range, Finset.card_range] at hprod
  calc (p - FR.card) * (q - FC.card) ≤ (p - R0.card) * (q - C0.card) :=
        Nat.mul_le_mul (Nat.sub_le_sub_left hR0 p) (Nat.sub_le_sub_left hC0 q)
    _ ≤ FM.card := hprod

#print axioms grid_ge_proof

end Erdos7
