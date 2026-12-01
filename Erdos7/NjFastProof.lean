import Erdos7.Defs

/-!
# Erdős #7: `NjFast_eq` (oturum L4, görev C)

Paper sketch.  For a DP state list `st` and a weight `g : ℕ → ℕ → ℕ` put
`stSum st g = Σ_{(s, L, n) ∈ st} n · g s L` (no key uniqueness needed).
* `njInsert x` adds `x.2.2 · g x.1 x.2.1` (merging equal keys does not change the sum).
* `njStep j d st` has `stSum = stSum st g + stSum st g'`, `g' s L = [s < j] g (s+1) (lcm L d)`.
* Invariant (foldl over a Nodup list of divisors, initial state `[(0, 1, 1)]`, processed set `A`):
  `stSum st g = Σ_{S ⊆ A} [|S| ≤ j] g |S| (lcm S)` for every `g`.  The step `d ∉ A` is
  `Finset.sum_powerset_insert` (`S ∌ d` and `S = insert d S'`, `lcm = lcm (lcm S') d`).
* With `g s L = [s = j] Q / L` and `(DList Q).toFinset = D Q` this is `Nj Q j`.
-/

namespace Erdos7
namespace NjFastProof

open Finset

/-- `Σ_{(s, L, n) ∈ st} n · g s L`. -/
def stSum (st : List (ℕ × ℕ × ℕ)) (g : ℕ → ℕ → ℕ) : ℕ :=
  (st.map (fun x => x.2.2 * g x.1 x.2.1)).sum

theorem stSum_cons (x : ℕ × ℕ × ℕ) (st : List (ℕ × ℕ × ℕ)) (g : ℕ → ℕ → ℕ) :
    stSum (x :: st) g = x.2.2 * g x.1 x.2.1 + stSum st g := by
  simp [stSum]

theorem stSum_njInsert (x : ℕ × ℕ × ℕ) (g : ℕ → ℕ → ℕ) :
    ∀ st : List (ℕ × ℕ × ℕ), stSum (njInsert x st) g = stSum st g + x.2.2 * g x.1 x.2.1
  | [] => by simp [njInsert, stSum]
  | y :: ys => by
    unfold njInsert
    split_ifs with h
    · rw [stSum_cons, stSum_cons]
      obtain ⟨h1, h2⟩ := h
      simp only
      rw [h1, h2]
      ring
    · rw [stSum_cons, stSum_cons, stSum_njInsert x g ys]
      ring

theorem stSum_foldl_insert (g : ℕ → ℕ → ℕ) :
    ∀ (L st : List (ℕ × ℕ × ℕ)),
      stSum (L.foldl (fun acc x => njInsert x acc) st) g = stSum st g + stSum L g
  | [], st => by simp [stSum]
  | x :: L, st => by
    rw [List.foldl_cons, stSum_foldl_insert g L, stSum_njInsert, stSum_cons]
    ring

theorem stSum_filter_map (j d : ℕ) (g : ℕ → ℕ → ℕ) :
    ∀ st : List (ℕ × ℕ × ℕ),
      stSum ((st.filter (fun x => x.1 < j)).map (fun x => (x.1 + 1, Nat.lcm x.2.1 d, x.2.2))) g =
        stSum st (fun s L => if s < j then g (s + 1) (Nat.lcm L d) else 0)
  | [] => by simp [stSum]
  | x :: st => by
    rw [List.filter_cons]
    by_cases hx : x.1 < j
    · simp only [hx, decide_true, ite_true, List.map_cons]
      rw [stSum_cons, stSum_cons, stSum_filter_map j d g st]
      simp [hx]
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false]
      rw [stSum_cons, stSum_filter_map j d g st]
      simp [hx]

theorem stSum_njStep (j d : ℕ) (st : List (ℕ × ℕ × ℕ)) (g : ℕ → ℕ → ℕ) :
    stSum (njStep j d st) g =
      stSum st g + stSum st (fun s L => if s < j then g (s + 1) (Nat.lcm L d) else 0) := by
  unfold njStep
  rw [stSum_foldl_insert, stSum_filter_map]

/-- The invariant: `st` represents the subsets of `A` of size `≤ j`. -/
def Inv (j : ℕ) (st : List (ℕ × ℕ × ℕ)) (A : Finset ℕ) : Prop :=
  ∀ g : ℕ → ℕ → ℕ,
    stSum st g = ∑ S ∈ A.powerset, if S.card ≤ j then g S.card (S.lcm id) else 0

theorem Inv_init (j : ℕ) : Inv j [(0, 1, 1)] ∅ := by
  intro g
  simp [stSum]

theorem Inv_step (j d : ℕ) (st : List (ℕ × ℕ × ℕ)) (A : Finset ℕ) (hd : d ∉ A)
    (h : Inv j st A) : Inv j (njStep j d st) (insert d A) := by
  intro g
  rw [stSum_njStep, h g, h, Finset.sum_powerset_insert hd]
  congr 1
  refine Finset.sum_congr rfl (fun S hS => ?_)
  have hdS : d ∉ S := fun hm => hd (Finset.mem_powerset.mp hS hm)
  rw [Finset.card_insert_of_notMem hdS, Finset.lcm_insert, lcm_eq_nat_lcm, id, Nat.lcm_comm]
  by_cases h1 : S.card < j
  · simp [h1, h1.le, Nat.succ_le_of_lt h1]
  · have h2 : ¬ S.card + 1 ≤ j := by omega
    simp [h1, h2]

theorem Inv_foldl (j : ℕ) :
    ∀ (l : List ℕ) (st : List (ℕ × ℕ × ℕ)) (A : Finset ℕ), l.Nodup →
      (∀ d ∈ l, d ∉ A) → Inv j st A →
        Inv j (l.foldl (fun st d => njStep j d st) st) (A ∪ l.toFinset)
  | [], st, A, _, _, h => by simpa using h
  | d :: l, st, A, hl, hA, h => by
    rw [List.foldl_cons]
    have hd : d ∉ A := hA d (List.mem_cons_self ..)
    have h' := Inv_step j d st A hd h
    have hl' := (List.nodup_cons.mp hl)
    have := Inv_foldl j l (njStep j d st) (insert d A) hl'.2 (by
      intro e he hmem
      rw [Finset.mem_insert] at hmem
      rcases hmem with rfl | hmem
      · exact hl'.1 he
      · exact hA e (List.mem_cons_of_mem _ he) hmem) h'
    have heq : insert d A ∪ l.toFinset = A ∪ (d :: l).toFinset := by
      ext e; simp
    rw [heq] at this
    exact this

theorem foldl_add (h : ℕ × ℕ × ℕ → ℕ) :
    ∀ (L : List (ℕ × ℕ × ℕ)) (a : ℕ), L.foldl (fun acc x => acc + h x) a = a + (L.map h).sum
  | [], a => by simp
  | x :: L, a => by
    rw [List.foldl_cons, foldl_add h L, List.map_cons, List.sum_cons]
    ring

theorem sum_filter_map (j Q : ℕ) :
    ∀ L : List (ℕ × ℕ × ℕ),
      ((L.filter (fun x => x.1 = j)).map (fun x => x.2.2 * (Q / x.2.1))).sum =
        stSum L (fun s M => if s = j then Q / M else 0)
  | [] => by simp [stSum]
  | x :: L => by
    rw [List.filter_cons, stSum_cons]
    by_cases hx : x.1 = j
    · simp only [hx, decide_true, ite_true, List.map_cons, List.sum_cons]
      rw [sum_filter_map j Q L]
    · simp only [hx, decide_false, Bool.false_eq_true, ite_false, mul_zero, zero_add]
      exact sum_filter_map j Q L

theorem DList_nodup (Q : ℕ) : (DList Q).Nodup :=
  (List.nodup_range).filter _

theorem DList_toFinset (Q : ℕ) : (DList Q).toFinset = D Q := by
  ext d
  simp only [DList, D, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq, Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨hd, h1, h2⟩
    refine ⟨⟨Nat.dvd_of_mod_eq_zero h2, ?_⟩, h1⟩
    rintro rfl
    omega
  · rintro ⟨⟨hdvd, hQ⟩, h1⟩
    exact ⟨Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero hQ) hdvd), h1,
      Nat.mod_eq_zero_of_dvd hdvd⟩

end NjFastProof

open NjFastProof in
/-- `NjFast_eq` (Skeleton (v)), proved: statement verbatim. -/
theorem NjFast_eq_proof (Q j : ℕ) : NjFast Q j = Nj Q j := by
  have hinv := Inv_foldl j (DList Q) [(0, 1, 1)] ∅ (DList_nodup Q) (by simp) (Inv_init j)
  rw [Finset.empty_union, DList_toFinset] at hinv
  unfold NjFast Nj
  rw [foldl_add, zero_add, sum_filter_map, hinv, Finset.powersetCard_eq_filter,
    Finset.sum_filter]
  refine Finset.sum_congr rfl (fun S _ => ?_)
  by_cases h : S.card = j
  · simp [h]
  · by_cases h' : S.card ≤ j <;> simp [h, h']

end Erdos7
