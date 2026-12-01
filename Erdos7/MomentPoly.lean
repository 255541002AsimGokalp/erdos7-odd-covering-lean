import Erdos7.Defs
import Erdos7.Joint

/-!
# Erdős #7: `moment_bound_poly` (oturum L4, görev C)

Paper sketch.  Apply `joint_moment_bound_proof` with the three systems all equal to `α`,
`G r _ _ := t ≤ r` and the coefficient list `κs = [((j, 0, 0), c j) : j ≤ J]`.
* `kappaEval κs r c m = Σ_{j ≤ J} c_j C(r, j)` (since `C(·, 0) = 1`), so `hpoly` transfers.
* Entries of degree `≥ 2` are `j ≥ 2`, where `c_j ≥ 0`.
* `Nabg Q j 0 0 = Nj Q j` (`powersetCard 0 = {∅}`), so
  `kappaN Q κs = Σ_{j ≤ J} c_j N_j = c_0 N_0 + c_1 N_1 + Σ_{2 ≤ j ≤ J} c_j N_j`
  (split of `range (J+1)` uses `1 ≤ J`), with `N_0 = Q / lcm ∅ = Q` and
  `N_1 = Σ_{e ∈ D Q} Q / e`.
-/

namespace Erdos7
namespace MomentPoly

open Finset

theorem Nabg_j00 (Q j : ℕ) : Nabg Q j 0 0 = Nj Q j := by
  unfold Nabg Nj
  refine Finset.sum_congr rfl (fun S _ => ?_)
  simp [Finset.powersetCard_zero]

theorem Nj_zero (Q : ℕ) : Nj Q 0 = Q := by
  simp [Nj]

theorem Nj_one (Q : ℕ) : Nj Q 1 = ∑ e ∈ D Q, Q / e := by
  unfold Nj
  rw [Finset.powersetCard_one, Finset.sum_map]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  simp

theorem list_range_sum {β : Type*} [AddCommMonoid β] (n : ℕ) (f : ℕ → β) :
    ((List.range n).map f).sum = ∑ j ∈ Finset.range n, f j := by
  rw [Finset.sum_eq_multiset_sum]
  rfl

end MomentPoly

open MomentPoly in
/-- `moment_bound_poly` (Skeleton (v)), proved: statement verbatim. -/
theorem moment_bound_poly_proof (Q t J : ℕ) (hQ : 0 < Q) (hJ : 1 ≤ J) (α : ℕ → ℤ) (c : ℕ → ℚ)
    (hc : ∀ j, 2 ≤ j → j ≤ J → 0 ≤ c j)
    (hpoly : ∀ r ≤ (D Q).card,
      (if t ≤ r then (1 : ℚ) else 0) ≤ ∑ j ∈ Finset.range (J + 1), c j * (r.choose j : ℚ)) :
    (((Finset.range Q).filter (fun y : ℕ => t ≤ mult Q α y)).card : ℚ) ≤
      c 0 * Q + c 1 * ∑ e ∈ D Q, ((Q / e : ℕ) : ℚ) +
        ∑ j ∈ Finset.Icc 2 J, c j * (Nj Q j : ℚ) := by
  set κs : List ((ℕ × ℕ × ℕ) × ℚ) := (List.range (J + 1)).map (fun j => ((j, 0, 0), c j))
    with hκs
  have hκ : ∀ x ∈ κs, 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2 → 0 ≤ x.2 := by
    intro x hx h2
    rw [hκs, List.mem_map] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [List.mem_range] at hj
    simp only [add_zero] at h2
    exact hc j h2 (by omega)
  have hEval : ∀ r m k, kappaEval κs r m k = ∑ j ∈ Finset.range (J + 1), c j * (r.choose j : ℚ) := by
    intro r m k
    unfold kappaEval
    rw [hκs, List.map_map]
    rw [← list_range_sum]
    congr 1
    refine List.map_congr_left (fun j _ => ?_)
    simp
  have hN : kappaN Q κs = ∑ j ∈ Finset.range (J + 1), c j * (Nj Q j : ℚ) := by
    unfold kappaN
    rw [hκs, List.map_map]
    rw [← list_range_sum]
    congr 1
    refine List.map_congr_left (fun j _ => ?_)
    simp [Nabg_j00]
  have hmain := joint_moment_bound_proof Q hQ α α α κs hκ (fun r _ _ => t ≤ r)
    (fun r hr m _ k _ => by rw [hEval]; exact hpoly r hr)
  refine le_of_le_of_eq hmain ?_
  rw [hN]
  have hsplit : Finset.range (J + 1) = Finset.range 2 ∪ Finset.Icc 2 J := by
    ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Icc]; omega
  have hdisj : Disjoint (Finset.range 2) (Finset.Icc 2 J) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_range, Finset.mem_Icc] at h1 h2
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_zero, Nj_zero, Nj_one]
  push_cast
  ring

end Erdos7
