import Erdos7.Defs
import Erdos7.NjKernel

/-!
# Erdős #7: kernel-computable `Nabg` over the factorisation divisor list (L4 prep)

`lcmsOf l j` lists `lcm S` for all `j`-subsets `S` of the list `l` (as sublists);
`NabgL f a b g` is the triple list sum of `Q / lcm(x, y, z)`.  Bridge `NabgL_eq`:
`NabgL f a b g = Nabg (qOf f) a b g` for valid `f` (via `toFinset_dList`, `nodup_dList` and
`(Sr ∪ Sc ∪ Sm).lcm id = lcm (lcm (Sr.lcm id) (Sc.lcm id)) (Sm.lcm id)`).

Paper proof of `lcmsOf_sum`: induction on `l`; for `a :: l` and `j + 1`, the `(j+1)`-subsets of
`insert a l` are those of `l` plus `insert a t` for the `j`-subsets `t` of `l`
(`sum_powersetCard_succ_insert`), and `lcm (insert a t) = lcm a (lcm t)`.
-/

namespace Erdos7.NjKernel

open Finset

/-- `lcm S` for all `j`-subsets `S` of `l` (subsets as sublists). -/
def lcmsOf : List ℕ → ℕ → List ℕ
  | _, 0 => [1]
  | [], _ + 1 => []
  | d :: rest, j + 1 => lcmsOf rest (j + 1) ++ (lcmsOf rest j).map (Nat.lcm d)

theorem lcmsOf_sum {β : Type*} [AddCommMonoid β] : ∀ (l : List ℕ), l.Nodup → ∀ (j : ℕ)
    (F : ℕ → β), ((lcmsOf l j).map F).sum = ∑ S ∈ l.toFinset.powersetCard j, F (S.lcm id)
  | [], _, 0, F => by simp [lcmsOf]
  | [], _, j + 1, F => by
    rw [List.toFinset_nil, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
    simp [lcmsOf]
  | a :: l, _, 0, F => by simp [lcmsOf]
  | a :: l, hl, j + 1, F => by
    have ha : a ∉ l.toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.mp hl).1
    have hl' := (List.nodup_cons.mp hl).2
    rw [lcmsOf, List.map_append, List.sum_append, List.map_map, List.toFinset_cons,
      sum_powersetCard_succ_insert ha, lcmsOf_sum l hl' (j + 1) F,
      lcmsOf_sum l hl' j (F ∘ Nat.lcm a)]
    congr 1
    refine Finset.sum_congr rfl (fun S _ => ?_)
    simp only [Function.comp_apply, Finset.lcm_insert, lcm_eq_nat_lcm, id]

/-- List form of `N_{αβγ}(Q)` over the factorisation divisor list. -/
def NabgL (f : List (ℕ × ℕ)) (a b g : ℕ) : ℕ :=
  ((lcmsOf (dList f) a).map fun x => ((lcmsOf (dList f) b).map fun y =>
    ((lcmsOf (dList f) g).map fun z => qOf f / Nat.lcm (Nat.lcm x y) z).sum).sum).sum

/-- Bridge: `NabgL f a b g = Nabg (qOf f) a b g` for a valid factorisation `f`. -/
theorem NabgL_eq (f : List (ℕ × ℕ)) (hf : Valid f) (a b g : ℕ) :
    NabgL f a b g = Nabg (qOf f) a b g := by
  have hn := nodup_dList f hf
  unfold NabgL Nabg
  rw [← toFinset_dList f hf, lcmsOf_sum _ hn a]
  apply Finset.sum_congr rfl; intro Sr _
  rw [lcmsOf_sum _ hn b]
  apply Finset.sum_congr rfl; intro Sc _
  rw [lcmsOf_sum _ hn g]
  apply Finset.sum_congr rfl; intro Sm _
  simp only [Finset.lcm_union, lcm_eq_nat_lcm]

/-! ### Sanity checks (`decide +kernel`; reference values from a Python script) -/

-- `Q = 15`, `D = {3, 5, 15}`: `N_{110} = 15`, `N_{111} = 33`.
example : NabgL [(3,1),(5,1)] 1 1 0 = 15 := by decide +kernel
example : NabgL [(3,1),(5,1)] 1 1 1 = 33 := by decide +kernel
-- consistency with `N_3`: `Q = 315`, `N_{300} = N_3 = 361`.
example : NabgL [(3,2),(5,1),(7,1)] 3 0 0 = N3a [(3,2),(5,1),(7,1)] := by decide +kernel
example : NabgL [(3,2),(5,1),(7,1)] 3 0 0 = 361 := by decide +kernel

/- Timing (oturum L3, measured in a scratch copy of this file; not run here to keep the build fast):
`Q' = 155925 = 3^4 5^2 7 11`, `|D| = 59` (Python reference values):
  example : NabgL [(3,4),(5,2),(7,1),(11,1)] 1 1 1 = 8648667 := by decide +kernel  -- ~15 s
  example : NabgL [(3,4),(5,2),(7,1),(11,1)] 2 1 0 = 3859917 := by decide +kernel  -- ~18 s
(file total 18.3 s / 22.1 s wall vs. ~3.6 s without them; both checks succeed.) -/

end Erdos7.NjKernel
