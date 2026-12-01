import Erdos7.Defs

/-!
# `certT n ↔ G(n) < 1`

Oturum L2, ajan Y.  Source: `experiments/l3_proof_sketch.md` §3c (Teorem 3c, iki biçimin denkliği).

Paper sketch.  `P = primeFactors n`, `k_p = v_p(n)`, `M_p < p^{k_p}` (so `K_p > 0` and
`K_p + M_p = p^{k_p}`), `x_p = M_p / K_p`, `K = ∏ K_p`.  Then `∏ (1 + x_p) = ∏ p^{k_p} / K = n / K`
and `Σ x_p = S / K` with `S = Σ_p M_p ∏_{q ≠ p} K_q`; hence
`G(n) < 1 ⟺ n/K - 1 - S/K < 1 ⟺ n < 2K + S ⟺ certT n`.
-/

namespace Erdos7

open Finset

theorem Mp_lt_pow (n p : ℕ) (hp : 2 ≤ p) : Mp n p < p ^ n.factorization p := by
  unfold Mp
  have h1 : 1 ≤ p ^ n.factorization p := Nat.one_le_pow _ _ (by omega)
  calc (p ^ n.factorization p - 1) / (p - 1) ≤ p ^ n.factorization p - 1 := Nat.div_le_self _ _
    _ < p ^ n.factorization p := by omega

theorem certT_iff_G (n : ℕ) (hn : 0 < n) : certT n ↔ Gn n < 1 := by
  have hp2 : ∀ p ∈ n.primeFactors, 2 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).two_le
  have hMK : ∀ p ∈ n.primeFactors, (Kp n p : ℚ) + Mp n p = (p : ℚ) ^ n.factorization p := by
    intro p hp
    have := Mp_lt_pow n p (hp2 p hp)
    unfold Kp
    rw [Nat.cast_sub this.le]
    push_cast
    ring
  have hKpos : ∀ p ∈ n.primeFactors, (0 : ℚ) < Kp n p := by
    intro p hp
    have := Mp_lt_pow n p (hp2 p hp)
    unfold Kp
    exact_mod_cast Nat.sub_pos_of_lt this
  have hK : (0 : ℚ) < ∏ p ∈ n.primeFactors, (Kp n p : ℚ) := Finset.prod_pos hKpos
  have hx : ∀ p, xK p (n.factorization p) = (Mp n p : ℚ) / Kp n p := fun p => rfl
  have hprod : ∏ p ∈ n.primeFactors, (1 + (Mp n p : ℚ) / Kp n p) =
      (n : ℚ) / ∏ p ∈ n.primeFactors, (Kp n p : ℚ) := by
    have h1 : ∀ p ∈ n.primeFactors,
        1 + (Mp n p : ℚ) / Kp n p = (p : ℚ) ^ n.factorization p / Kp n p := by
      intro p hp
      rw [← hMK p hp]
      field_simp [(hKpos p hp).ne']
    rw [Finset.prod_congr rfl h1, Finset.prod_div_distrib]
    congr 1
    have h2 := Nat.prod_factorization_pow_eq_self hn.ne'
    rw [Finsupp.prod, Nat.support_factorization] at h2
    exact_mod_cast h2
  have hsum : ∑ p ∈ n.primeFactors, (Mp n p : ℚ) / Kp n p =
      (∑ p ∈ n.primeFactors, (Mp n p : ℚ) * ∏ q ∈ n.primeFactors.erase p, (Kp n q : ℚ)) /
        ∏ p ∈ n.primeFactors, (Kp n p : ℚ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← Finset.mul_prod_erase n.primeFactors (fun q => (Kp n q : ℚ)) hp]
    have h1 := (hKpos p hp).ne'
    have h2 : ∏ q ∈ n.primeFactors.erase p, (Kp n q : ℚ) ≠ 0 :=
      (Finset.prod_pos (fun q hq => hKpos q (Finset.mem_of_mem_erase hq))).ne'
    field_simp
  have hcast : certT n ↔ (n : ℚ) < 2 * ∏ p ∈ n.primeFactors, (Kp n p : ℚ) +
      ∑ p ∈ n.primeFactors, (Mp n p : ℚ) * ∏ q ∈ n.primeFactors.erase p, (Kp n q : ℚ) := by
    unfold certT Kprod
    rw [← Nat.cast_lt (α := ℚ)]
    push_cast
    rfl
  rw [hcast]
  unfold Gn Gx
  simp only [hx]
  rw [hprod, hsum]
  set K := ∏ p ∈ n.primeFactors, (Kp n p : ℚ)
  set S := ∑ p ∈ n.primeFactors, (Mp n p : ℚ) * ∏ q ∈ n.primeFactors.erase p, (Kp n q : ℚ)
  rw [show (n : ℚ) / K - 1 - S / K = (n - S) / K - 1 by field_simp; ring, sub_lt_iff_lt_add,
    div_lt_iff₀ hK]
  constructor <;> intro h <;> linarith

end Erdos7
