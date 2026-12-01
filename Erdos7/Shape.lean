import Erdos7.Defs

/-!
# Erdős #7: monotonicity of `x_p(k) = M/K` (§3c (vii)(a), (b))

Statements copied verbatim from `Erdos7/Skeleton.lean` (same names).
Paper proof: with `N = p^k`, `M = (N - 1)/(p - 1)` (exact, `M (p - 1) = N - 1`) and
`K = N - M`, one gets `x_p(k) = M/K = (N - 1)/((p - 2) N + 1)` (`xK_eq`).
* (a) `N ↦ (N - 1)/((p - 2) N + 1)` is increasing:
  `(N' - 1)((p - 2) N + 1) - (N - 1)((p - 2) N' + 1) = (p - 1)(N' - N)`.
* (b) with `A = p^k - 1 ≥ p - 1`, `B = q^k - 1 > 0`, `q ≥ p + 2` (both odd):
  `A((q - 2) q^k + 1) - B((p - 2) p^k + 1) = (q - p) A B + (q - 1) A - (p - 1) B > 0`.
-/

namespace Erdos7

/-- Closed form `x_p(k) = (p^k - 1)/((p - 2) p^k + 1)` for `p ≥ 2`. -/
theorem xK_eq (p k : ℕ) (hp : 2 ≤ p) :
    xK p k = ((p : ℚ) ^ k - 1) / (((p : ℚ) - 2) * (p : ℚ) ^ k + 1) := by
  have hMs : (p ^ k - 1) / (p - 1) = ∑ i ∈ Finset.range k, p ^ i :=
    (Nat.geomSum_eq hp k).symm
  have hMle : (p ^ k - 1) / (p - 1) ≤ p ^ k := (Nat.div_le_self _ _).trans (Nat.sub_le _ _)
  have hMq : (((p ^ k - 1) / (p - 1) : ℕ) : ℚ) * ((p : ℚ) - 1) = (p : ℚ) ^ k - 1 := by
    rw [hMs]
    push_cast
    exact geom_sum_mul _ _
  unfold xK
  rw [Nat.cast_sub hMle, Nat.cast_pow]
  generalize (((p ^ k - 1) / (p - 1) : ℕ) : ℚ) = M at hMq ⊢
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hN : (1 : ℚ) ≤ (p : ℚ) ^ k := one_le_pow₀ (by linarith)
  have hD : 0 < ((p : ℚ) - 2) * (p : ℚ) ^ k + 1 := by
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ p - 2) (by linarith : (0 : ℚ) ≤ (p : ℚ) ^ k)
    linarith
  have hK : 0 < (p : ℚ) ^ k - M := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr hN)]
  rw [div_eq_div_iff hK.ne' hD.ne']
  linear_combination (p : ℚ) ^ k * hMq

/-- (a) `x_p(k)` is increasing in `k`.
Source: `experiments/l3_proof_sketch.md` §3c (vii)(a). -/
theorem xK_mono_k (p k k' : ℕ) (hp : 2 ≤ p) (hkk' : k ≤ k') : xK p k ≤ xK p k' := by
  rw [xK_eq p k hp, xK_eq p k' hp]
  have hp' : (2 : ℚ) ≤ p := by exact_mod_cast hp
  have hN : (1 : ℚ) ≤ (p : ℚ) ^ k := one_le_pow₀ (by linarith)
  have hNN : (p : ℚ) ^ k ≤ (p : ℚ) ^ k' := pow_le_pow_right₀ (by linarith) hkk'
  have hD : 0 < ((p : ℚ) - 2) * (p : ℚ) ^ k + 1 := by
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ p - 2) (by linarith : (0 : ℚ) ≤ (p : ℚ) ^ k)
    linarith
  have hD' : 0 < ((p : ℚ) - 2) * (p : ℚ) ^ k' + 1 := by
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ p - 2) (by linarith : (0 : ℚ) ≤ (p : ℚ) ^ k')
    linarith
  rw [div_le_div_iff₀ hD hD']
  nlinarith [mul_le_mul_of_nonneg_left hNN (by linarith : (0 : ℚ) ≤ p - 1)]

/-- (b) For odd primes `p < q` and `k ≥ 1`: `x_q(k) < x_p(k)`.
Source: `experiments/l3_proof_sketch.md` §3c (vii)(b). -/
theorem xK_anti_p (p q k : ℕ) (hp : p.Prime) (hq : q.Prime) (hp2 : p ≠ 2) (hpq : p < q)
    (hk : 1 ≤ k) : xK q k < xK p k := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hqp : p + 2 ≤ q := by
    rcases hp.eq_two_or_odd with h | h
    · omega
    rcases hq.eq_two_or_odd with h' | h'
    · omega
    omega
  rw [xK_eq p k (by omega), xK_eq q k (by omega)]
  have hp' : (3 : ℚ) ≤ p := by exact_mod_cast hp3
  have hqp' : (p : ℚ) + 2 ≤ q := by exact_mod_cast hqp
  have hNp : (p : ℚ) ≤ (p : ℚ) ^ k := by
    calc (p : ℚ) = (p : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk
  have hNq : (q : ℚ) ≤ (q : ℚ) ^ k := by
    calc (q : ℚ) = (q : ℚ) ^ 1 := (pow_one _).symm
      _ ≤ (q : ℚ) ^ k := pow_le_pow_right₀ (by linarith) hk
  generalize (p : ℚ) ^ k = Np at hNp ⊢
  generalize (q : ℚ) ^ k = Nq at hNq ⊢
  have hDp : 0 < ((p : ℚ) - 2) * Np + 1 := by
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ p - 2) (by linarith : (0 : ℚ) ≤ Np)
    linarith
  have hDq : 0 < ((q : ℚ) - 2) * Nq + 1 := by
    have := mul_nonneg (by linarith : (0 : ℚ) ≤ q - 2) (by linarith : (0 : ℚ) ≤ Nq)
    linarith
  rw [div_lt_div_iff₀ hDq hDp]
  have h1 : 0 ≤ ((q : ℚ) - p - 2) * (Np - 1) * (Nq - 1) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have h2 : 0 ≤ (Np - p) * (Nq - 1) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 < ((p : ℚ) - 1) * (Nq - 1) := mul_pos (by linarith) (by linarith)
  have h4 : 0 < ((q : ℚ) - 1) * (Np - 1) := mul_pos (by linarith) (by linarith)
  nlinarith [h1, h2, h3, h4]

end Erdos7
