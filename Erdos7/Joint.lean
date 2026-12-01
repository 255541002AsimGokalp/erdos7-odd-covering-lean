import Erdos7.Defs
import Erdos7.NjKernel

/-!
# Erdős #7: joint moment bound (Skeleton (vii), `joint_moment_bound`)

Oturum L3 (parça).  Source: `experiments/a2_eleme.md` (ortak moment LP).

Paper sketch (`r(y) = mult Q αR y`, `c(y) = mult Q αC y`, `m(y) = mult Q αM y`, all `≤ |D Q|`):
* `#{y < Q : G} = Σ_y 1_G ≤ Σ_y kappaEval κs r c m` (`hpoly`)
  `= Σ_{x ∈ κs} κ_x · M_x`, `M_{αβγ} = Σ_{y<Q} C(r,α) C(c,β) C(m,γ)` (`jointMoment`).
* (M1) `M_{αβγ} ≤ N_{αβγ}`: `C(r(y), α) = #{Sr ⊆ D Q, |Sr| = α, y ∈ all classes of Sr}`; swapping
  sums, `M = Σ_{Sr,Sc,Sm} #{y < Q : y in all classes of Sr, Sc, Sm}`, and each count is
  `≤ Q / lcm(Sr ∪ Sc ∪ Sm)` (all solutions are congruent mod every `e` of the union).
* (M2) `M = N` when `α + β + γ ≤ 1` (degree-0: `Q = Q / lcm ∅`; degree 1: a class mod `e ∣ Q`
  has exactly `Q / e` points in `[0, Q)`).
* For `κ_x ≥ 0` (degree `≥ 2`) use (M1), for degree `≤ 1` use (M2) (`κ_x` may be negative);
  induction on the list `κs` gives `≤ kappaN Q κs`.

Proved here: the assembly `joint_moment_bound_of_moments` (from (M1), (M2) as hypotheses),
(M1) `jointMoment_le`, (M2) `jointMoment_eq_of_deg_le_one`, and `joint_moment_bound_proof`
(the statement of `Skeleton.joint_moment_bound` verbatim).
-/

namespace Erdos7

open Finset

/-- The joint moment `M_{αβγ} = Σ_{y<Q} C(r(y),α) C(c(y),β) C(m(y),γ)`. -/
def jointMoment (Q : ℕ) (αR αC αM : ℕ → ℤ) (a b g : ℕ) : ℕ :=
  ∑ y ∈ range Q, (mult Q αR y).choose a * (mult Q αC y).choose b * (mult Q αM y).choose g

/-- Assembly: (M1) and (M2) give the joint moment bound. -/
theorem joint_moment_bound_of_moments (Q : ℕ) (αR αC αM : ℕ → ℤ)
    (κs : List ((ℕ × ℕ × ℕ) × ℚ))
    (hκ : ∀ x ∈ κs, 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2 → 0 ≤ x.2)
    (G : ℕ → ℕ → ℕ → Prop) [∀ r c m, Decidable (G r c m)]
    (hpoly : ∀ r ≤ (D Q).card, ∀ c ≤ (D Q).card, ∀ m ≤ (D Q).card,
      (if G r c m then (1 : ℚ) else 0) ≤ kappaEval κs r c m)
    (hM1 : ∀ a b g, jointMoment Q αR αC αM a b g ≤ Nabg Q a b g)
    (hM2 : ∀ a b g, a + b + g ≤ 1 → jointMoment Q αR αC αM a b g = Nabg Q a b g) :
    (((Finset.range Q).filter (fun y : ℕ =>
        G (mult Q αR y) (mult Q αC y) (mult Q αM y))).card : ℚ) ≤ kappaN Q κs := by
  have step1 : (((Finset.range Q).filter (fun y : ℕ =>
        G (mult Q αR y) (mult Q αC y) (mult Q αM y))).card : ℚ) ≤
      ∑ y ∈ range Q, kappaEval κs (mult Q αR y) (mult Q αC y) (mult Q αM y) := by
    rw [Finset.card_filter]
    push_cast
    apply sum_le_sum
    intro y _
    exact hpoly _ (card_filter_le _ _) _ (card_filter_le _ _) _ (card_filter_le _ _)
  have step2 : ∀ L : List ((ℕ × ℕ × ℕ) × ℚ),
      (∀ x ∈ L, 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2 → 0 ≤ x.2) →
      ∑ y ∈ range Q, kappaEval L (mult Q αR y) (mult Q αC y) (mult Q αM y) ≤ kappaN Q L := by
    intro L
    induction L with
    | nil => intro _; simp [kappaEval, kappaN]
    | cons x xs ih =>
      intro hL
      simp only [kappaEval, kappaN, List.map_cons, List.sum_cons] at ih ⊢
      rw [Finset.sum_add_distrib]
      apply add_le_add
      · rw [← Finset.mul_sum]
        have hcast : (jointMoment Q αR αC αM x.1.1 x.1.2.1 x.1.2.2 : ℚ) =
            ∑ y ∈ range Q, (((mult Q αR y).choose x.1.1 * (mult Q αC y).choose x.1.2.1 *
              (mult Q αM y).choose x.1.2.2 : ℕ) : ℚ) := by
          simp only [jointMoment, Nat.cast_sum]
        rw [← hcast]
        by_cases hdeg : 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2
        · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hM1 _ _ _)
            (hL x (List.mem_cons_self ..) hdeg)
        · rw [hM2 _ _ _ (by omega)]
      · exact ih (fun x hx => hL x (List.mem_cons_of_mem _ hx))
  exact step1.trans (step2 κs hκ)

/-- `card_common_le` for an arbitrary predicate whose solutions are pairwise congruent mod every
`e ∈ S ⊆ D Q`: at most `Q / lcm S` of them in `[0, Q)`. -/
theorem card_common_le' (Q : ℕ) (hQ : 0 < Q) (S : Finset ℕ) (hS : S ⊆ D Q) (P : ℕ → Prop)
    [DecidablePred P]
    (hP : ∀ y y' : ℕ, P y → P y' → ∀ e ∈ S, (y : ℤ) ≡ (y' : ℤ) [ZMOD (e : ℤ)]) :
    ((range Q).filter P).card ≤ Q / S.lcm id := by
  have hLQ : S.lcm id ∣ Q := Finset.lcm_dvd (fun e he => by
    have := hS he
    simp only [D, Finset.mem_filter, Nat.mem_divisors] at this
    exact this.1.1)
  have hL0 : 0 < S.lcm id := Nat.pos_of_dvd_of_pos hLQ hQ
  rcases ((range Q).filter P).eq_empty_or_nonempty with h | ⟨y0, hy0⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : (range Q).filter P ⊆ (range Q).filter (fun y : ℕ => y ≡ y0 [MOD S.lcm id]) := by
      intro y hy
      rw [Finset.mem_filter] at hy hy0 ⊢
      refine ⟨hy.1, ?_⟩
      have hdiv : ∀ e ∈ S, (e : ℤ) ∣ (y0 : ℤ) - (y : ℤ) := fun e he =>
        Int.modEq_iff_dvd.mp (hP y y0 hy.2 hy0.2 e he)
      have hL : ((S.lcm id : ℕ) : ℤ) ∣ (y0 : ℤ) - (y : ℤ) := by
        rw [Int.natCast_dvd]
        exact Finset.lcm_dvd (fun e he => Int.natCast_dvd.mp (hdiv e he))
      exact (Int.natCast_modEq_iff).mp (Int.modEq_iff_dvd.mpr hL)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = Q / S.lcm id := by
        rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card Q hL0 y0,
          Nat.mod_eq_zero_of_dvd hLQ]
        simp

/-- `C(r(y), j) = Σ_{S ⊆ D Q, |S| = j} 1[y in all classes of S]`. -/
theorem choose_mult_eq (Q : ℕ) (α : ℕ → ℤ) (y : ℕ) (j : ℕ) :
    (mult Q α y).choose j = ∑ S ∈ (D Q).powersetCard j,
      if (∀ e ∈ S, (y : ℤ) ≡ α e [ZMOD (e : ℤ)]) then 1 else 0 := by
  rw [← Finset.card_filter]
  unfold mult
  rw [← Finset.card_powersetCard]
  congr 1
  ext S
  simp only [Finset.mem_powersetCard, Finset.mem_filter, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun e he => (h1 he).1, h2⟩, fun e he => (h1 he).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun e he => ⟨h1 he, h3 e he⟩, h2⟩

theorem triple_swap {ι α β γ : Type*} (Y : Finset ι) (I : Finset α) (J : Finset β)
    (K : Finset γ) (f : ι → α → ℕ) (g : ι → β → ℕ) (h : ι → γ → ℕ) :
    ∑ y ∈ Y, (∑ i ∈ I, f y i) * (∑ j ∈ J, g y j) * (∑ k ∈ K, h y k) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, ∑ y ∈ Y, f y i * g y j * h y k := by
  have hy : ∀ y, (∑ i ∈ I, f y i) * (∑ j ∈ J, g y j) * (∑ k ∈ K, h y k) =
      ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, f y i * g y j * h y k := by
    intro y
    rw [Finset.sum_mul_sum, Finset.sum_mul]
    apply sum_congr rfl; intro i _
    rw [Finset.sum_mul_sum]
  calc ∑ y ∈ Y, (∑ i ∈ I, f y i) * (∑ j ∈ J, g y j) * (∑ k ∈ K, h y k)
      = ∑ y ∈ Y, ∑ i ∈ I, ∑ j ∈ J, ∑ k ∈ K, f y i * g y j * h y k :=
        sum_congr rfl (fun y _ => hy y)
    _ = ∑ i ∈ I, ∑ y ∈ Y, ∑ j ∈ J, ∑ k ∈ K, f y i * g y j * h y k := Finset.sum_comm
    _ = ∑ i ∈ I, ∑ j ∈ J, ∑ y ∈ Y, ∑ k ∈ K, f y i * g y j * h y k :=
        sum_congr rfl (fun i _ => Finset.sum_comm)
    _ = _ := sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => Finset.sum_comm))

/-- Moment identity: `M_{αβγ} = Σ_{Sr,Sc,Sm} #{y < Q : y in all classes of Sr, Sc, Sm}`. -/
theorem jointMoment_eq (Q : ℕ) (αR αC αM : ℕ → ℤ) (a b g : ℕ) :
    jointMoment Q αR αC αM a b g =
      ∑ Sr ∈ (D Q).powersetCard a, ∑ Sc ∈ (D Q).powersetCard b, ∑ Sm ∈ (D Q).powersetCard g,
        ((range Q).filter (fun y : ℕ => (∀ e ∈ Sr, (y : ℤ) ≡ αR e [ZMOD (e : ℤ)]) ∧
          (∀ e ∈ Sc, (y : ℤ) ≡ αC e [ZMOD (e : ℤ)]) ∧
          (∀ e ∈ Sm, (y : ℤ) ≡ αM e [ZMOD (e : ℤ)]))).card := by
  unfold jointMoment
  simp only [choose_mult_eq]
  rw [triple_swap]
  apply sum_congr rfl; intro Sr _
  apply sum_congr rfl; intro Sc _
  apply sum_congr rfl; intro Sm _
  rw [Finset.card_filter]
  apply sum_congr rfl; intro y _
  split_ifs <;> simp_all

/-- (M1) `M_{αβγ} ≤ N_{αβγ}`. -/
theorem jointMoment_le (Q : ℕ) (hQ : 0 < Q) (αR αC αM : ℕ → ℤ) (a b g : ℕ) :
    jointMoment Q αR αC αM a b g ≤ Nabg Q a b g := by
  rw [jointMoment_eq]
  unfold Nabg
  apply sum_le_sum; intro Sr hSr
  apply sum_le_sum; intro Sc hSc
  apply sum_le_sum; intro Sm hSm
  apply card_common_le' Q hQ _ (union_subset (union_subset (mem_powersetCard.mp hSr).1
    (mem_powersetCard.mp hSc).1) (mem_powersetCard.mp hSm).1)
  intro y y' hy hy' e he
  rcases mem_union.mp he with he | he
  · rcases mem_union.mp he with he | he
    · exact (hy.1 e he).trans (hy'.1 e he).symm
    · exact (hy.2.1 e he).trans (hy'.2.1 e he).symm
  · exact (hy.2.2 e he).trans (hy'.2.2 e he).symm

/-- A class `c mod e`, `e ∣ Q`, has exactly `Q / e` points in `[0, Q)`. -/
theorem card_class_eq (Q e : ℕ) (hQ : 0 < Q) (he : e ∣ Q) (c : ℤ) :
    ((range Q).filter (fun y : ℕ => (y : ℤ) ≡ c [ZMOD (e : ℤ)])).card = Q / e := by
  have he0 : 0 < e := Nat.pos_of_dvd_of_pos he hQ
  have hc0 : 0 ≤ c % (e : ℤ) := Int.emod_nonneg c (by exact_mod_cast he0.ne')
  have hfilt : (range Q).filter (fun y : ℕ => (y : ℤ) ≡ c [ZMOD (e : ℤ)]) =
      (range Q).filter (fun y : ℕ => y ≡ (c % (e : ℤ)).toNat [MOD e]) := by
    apply filter_congr
    intro y _
    rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg hc0]
    constructor
    · intro h; exact h.trans (Int.mod_modEq c e).symm
    · intro h; exact h.trans (Int.mod_modEq c e)
  rw [hfilt, ← Nat.count_eq_card_filter_range, Nat.count_modEq_card Q he0,
    Nat.mod_eq_zero_of_dvd he]
  simp

/-- Degree `≤ 1` terms of the moment identity are exact. -/
theorem joint_term_eq (Q : ℕ) (hQ : 0 < Q) (αR αC αM : ℕ → ℤ) (Sr Sc Sm : Finset ℕ)
    (hSr : Sr ⊆ D Q) (hSc : Sc ⊆ D Q) (hSm : Sm ⊆ D Q)
    (hcard : Sr.card + Sc.card + Sm.card ≤ 1) :
    ((range Q).filter (fun y : ℕ => (∀ e ∈ Sr, (y : ℤ) ≡ αR e [ZMOD (e : ℤ)]) ∧
          (∀ e ∈ Sc, (y : ℤ) ≡ αC e [ZMOD (e : ℤ)]) ∧
          (∀ e ∈ Sm, (y : ℤ) ≡ αM e [ZMOD (e : ℤ)]))).card = Q / (Sr ∪ Sc ∪ Sm).lcm id := by
  have hdvd : ∀ e ∈ D Q, e ∣ Q := fun e he => (Nat.mem_divisors.mp (mem_filter.mp he).1).1
  rcases Nat.eq_zero_or_pos Sr.card with hr | hr <;>
  rcases Nat.eq_zero_or_pos Sc.card with hc | hc <;>
  rcases Nat.eq_zero_or_pos Sm.card with hm | hm
  all_goals try omega
  · rw [card_eq_zero] at hr hc hm
    subst hr hc hm
    simp
  · obtain ⟨e, rfl⟩ := card_eq_one.mp (by omega : Sm.card = 1)
    rw [card_eq_zero] at hr hc
    subst hr hc
    simpa using card_class_eq Q e hQ (hdvd e (hSm (mem_singleton_self e))) (αM e)
  · obtain ⟨e, rfl⟩ := card_eq_one.mp (by omega : Sc.card = 1)
    rw [card_eq_zero] at hr hm
    subst hr hm
    simpa using card_class_eq Q e hQ (hdvd e (hSc (mem_singleton_self e))) (αC e)
  · obtain ⟨e, rfl⟩ := card_eq_one.mp (by omega : Sr.card = 1)
    rw [card_eq_zero] at hc hm
    subst hc hm
    simpa using card_class_eq Q e hQ (hdvd e (hSr (mem_singleton_self e))) (αR e)

/-- (M2) `M_{αβγ} = N_{αβγ}` when `α + β + γ ≤ 1`. -/
theorem jointMoment_eq_of_deg_le_one (Q : ℕ) (hQ : 0 < Q) (αR αC αM : ℕ → ℤ) (a b g : ℕ)
    (h : a + b + g ≤ 1) : jointMoment Q αR αC αM a b g = Nabg Q a b g := by
  rw [jointMoment_eq]
  unfold Nabg
  apply sum_congr rfl; intro Sr hSr
  apply sum_congr rfl; intro Sc hSc
  apply sum_congr rfl; intro Sm hSm
  rw [mem_powersetCard] at hSr hSc hSm
  exact joint_term_eq Q hQ αR αC αM Sr Sc Sm hSr.1 hSc.1 hSm.1
    (by rw [hSr.2, hSc.2, hSm.2]; exact h)

/-- `joint_moment_bound` (Skeleton (vii)), proved: statement verbatim. -/
theorem joint_moment_bound_proof (Q : ℕ) (hQ : 0 < Q) (αR αC αM : ℕ → ℤ)
    (κs : List ((ℕ × ℕ × ℕ) × ℚ))
    (hκ : ∀ x ∈ κs, 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2 → 0 ≤ x.2)
    (G : ℕ → ℕ → ℕ → Prop) [∀ r c m, Decidable (G r c m)]
    (hpoly : ∀ r ≤ (D Q).card, ∀ c ≤ (D Q).card, ∀ m ≤ (D Q).card,
      (if G r c m then (1 : ℚ) else 0) ≤ kappaEval κs r c m) :
    (((Finset.range Q).filter (fun y : ℕ =>
        G (mult Q αR y) (mult Q αC y) (mult Q αM y))).card : ℚ) ≤ kappaN Q κs := by
  exact joint_moment_bound_of_moments Q αR αC αM κs hκ G hpoly
    (jointMoment_le Q hQ αR αC αM) (jointMoment_eq_of_deg_le_one Q hQ αR αC αM)

end Erdos7
