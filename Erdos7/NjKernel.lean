import Erdos7.Defs

/-!
# Kernel evaluation of `N_j(Q') = Σ_{S ⊆ D Q', |S| = j} Q' / lcm S` (risk measurement)

Divisors are generated from the factorisation (no `Nat.divisors`).  Checked with
`decide +kernel` (no `native_decide`).  Reference values: experiments/a1_eleme.md (critic
CONFIRMED) for `675675`; a Python script for `155925`.
-/

namespace Erdos7.NjKernel

/-- `[p^0, …, p^k]`. -/
def powers (p k : ℕ) : List ℕ := (List.range (k + 1)).map (fun i => p ^ i)

/-- All divisors of `∏ p^k`, generated from the factorisation `[(p, k), …]`. -/
def divList : List (ℕ × ℕ) → List ℕ
  | [] => [1]
  | (p, k) :: rest => (powers p k).flatMap (fun q => (divList rest).map (fun d => q * d))

/-- `∏ p^k`. -/
def qOf : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, k) :: rest => p ^ k * qOf rest

/-- Divisors `> 1`. -/
def dList (f : List (ℕ × ℕ)) : List ℕ := (divList f).filter (fun d => 1 < d)

/-- `Σ_{c ∈ l} Q / lcm L c`. -/
def sum1 (Q L : ℕ) : List ℕ → ℕ
  | [] => 0
  | c :: rest => Q / Nat.lcm L c + sum1 Q L rest

/-- `Σ_{b < c in l} Q / lcm L b c`. -/
def sum2 (Q L : ℕ) : List ℕ → ℕ
  | [] => 0
  | b :: rest => sum1 Q (Nat.lcm L b) rest + sum2 Q L rest

/-- `Σ_{a < b < c in l} Q / lcm L a b c`. -/
def sum3 (Q L : ℕ) : List ℕ → ℕ
  | [] => 0
  | a :: rest => sum2 Q (Nat.lcm L a) rest + sum3 Q L rest

/-- (a) direct count `N_2`. -/
def N2a (f : List (ℕ × ℕ)) : ℕ := sum2 (qOf f) 1 (dList f)
/-- (a) direct count `N_3`. -/
def N3a (f : List (ℕ × ℕ)) : ℕ := sum3 (qOf f) 1 (dList f)

/-! ### Variant (b): subset DP, size-2 subsets merged by lcm -/

/-- Insert `(L, c)` into an lcm ↦ count list, merging equal keys. -/
def ins (L c : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [(L, c)]
  | (L', c') :: rest => if L = L' then (L', c' + c) :: rest else (L', c') :: ins L c rest

/-- `Σ_{(L, c) ∈ m} c * (Q / lcm L d)`. -/
def acc3 (Q d : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (L, c) :: rest => c * (Q / Nat.lcm L d) + acc3 Q d rest

/-- Insert `(lcm e d, 1)` for every `e` of the first list. -/
def insAll (d : ℕ) : List ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | [], m => m
  | e :: rest, m => insAll d rest (ins (Nat.lcm e d) 1 m)

/-- DP over the divisor list: `m1` = earlier elements, `m2` = merged lcms of earlier pairs,
returns `(N_2, N_3)`. -/
def dp (Q : ℕ) : List ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → ℕ × ℕ
  | [], _, _, a2, a3 => (a2, a3)
  | d :: rest, m1, m2, a2, a3 =>
      dp Q rest (d :: m1) (insAll d m1 m2) (a2 + sum1 Q d m1) (a3 + acc3 Q d m2)

/-- (b) `(N_2, N_3)` by the merged DP. -/
def NjDP (f : List (ℕ × ℕ)) : ℕ × ℕ := dp (qOf f) (dList f) [] [] 0 0

/-! ### Checks -/

-- `675675 = 3^3 5^2 7 11 13`: 96 divisors, `|D| = 95`.
example : (divList [(3,3),(5,2),(7,1),(11,1),(13,1)]).length = 96 ∧
    (dList [(3,3),(5,2),(7,1),(11,1),(13,1)]).length = 95 ∧
    qOf [(3,3),(5,2),(7,1),(11,1),(13,1)] = 675675 := by decide +kernel

-- (a) direct count
example : N2a [(3,3),(5,2),(7,1),(11,1),(13,1)] = 2006235 := by decide +kernel
example : N3a [(3,3),(5,2),(7,1),(11,1),(13,1)] = 6929125 := by decide +kernel
-- `155925 = 3^4 5^2 7 11` (`|D| = 59`; values from Python)
example : N2a [(3,4),(5,2),(7,1),(11,1)] = 362331 := by decide +kernel
example : N3a [(3,4),(5,2),(7,1),(11,1)] = 1045085 := by decide +kernel

-- (b) merged DP
example : NjDP [(3,3),(5,2),(7,1),(11,1),(13,1)] = (2006235, 6929125) := by decide +kernel
example : NjDP [(3,4),(5,2),(7,1),(11,1)] = (362331, 1045085) := by decide +kernel

end Erdos7.NjKernel

namespace Erdos7

/-! ### Moment bound (experiments/a1_eleme.md, Lemma 3)

`Nj` is `Erdos7.Nj` from `Erdos7/Defs.lean` (oturum L2: the duplicate definition was removed). -/

/-
Paper proof of `card_common_le`.  Points `y < Q` lying in every class `α e (mod e)`, `e ∈ S`,
are pairwise congruent mod every `e ∈ S`, hence mod `L = lcm S`; `L ∣ Q` (each `e ∣ Q`), so
they lie in one class mod `L` of `[0, Q)`, which has exactly `Q / L` elements.
-/
theorem card_common_le (Q : ℕ) (hQ : 0 < Q) (α : ℕ → ℤ) (S : Finset ℕ) (hS : S ⊆ D Q) :
    ((Finset.range Q).filter (fun y : ℕ => ∀ e ∈ S, (y : ℤ) ≡ α e [ZMOD (e : ℤ)])).card ≤
      Q / S.lcm id := by
  have hLQ : S.lcm id ∣ Q := Finset.lcm_dvd (fun e he => by
    have := hS he
    simp only [D, Finset.mem_filter, Nat.mem_divisors] at this
    exact this.1.1)
  have hL0 : 0 < S.lcm id := Nat.pos_of_dvd_of_pos hLQ hQ
  rcases ((Finset.range Q).filter
      (fun y : ℕ => ∀ e ∈ S, (y : ℤ) ≡ α e [ZMOD (e : ℤ)])).eq_empty_or_nonempty with h | ⟨y0, hy0⟩
  · rw [h, Finset.card_empty]
    exact Nat.zero_le _
  · have hsub : (Finset.range Q).filter (fun y : ℕ => ∀ e ∈ S, (y : ℤ) ≡ α e [ZMOD (e : ℤ)]) ⊆
        (Finset.range Q).filter (fun y : ℕ => y ≡ y0 [MOD S.lcm id]) := by
      intro y hy
      rw [Finset.mem_filter] at hy hy0 ⊢
      refine ⟨hy.1, ?_⟩
      have hdiv : ∀ e ∈ S, (e : ℤ) ∣ (y0 : ℤ) - (y : ℤ) := fun e he =>
        Int.modEq_iff_dvd.mp ((hy.2 e he).trans (hy0.2 e he).symm)
      have hL : ((S.lcm id : ℕ) : ℤ) ∣ (y0 : ℤ) - (y : ℤ) := by
        rw [Int.natCast_dvd]
        exact Finset.lcm_dvd (fun e he => Int.natCast_dvd.mp (hdiv e he))
      exact (Int.natCast_modEq_iff).mp (Int.modEq_iff_dvd.mpr hL)
    calc _ ≤ _ := Finset.card_le_card hsub
      _ = Q / S.lcm id := by
        rw [← Nat.count_eq_card_filter_range, Nat.count_modEq_card Q hL0 y0,
          Nat.mod_eq_zero_of_dvd hLQ]
        simp

/-
Paper proof of `moment_bound` (double counting).  With `M(y) = {e ∈ D Q : y ≡ α e (mod e)}`,
`#{y : t ≤ r(y)} · C(t, j) ≤ Σ_{y<Q} C(r(y), j) = Σ_{y<Q} #{S ⊆ M(y), |S| = j}
 = Σ_{S ⊆ D Q, |S| = j} #{y < Q : S ⊆ M(y)} ≤ Σ_S Q / lcm S = N_j(Q)`.
-/
theorem moment_bound (Q j t : ℕ) (hQ : 0 < Q) (α : ℕ → ℤ) :
    ((Finset.range Q).filter (fun y : ℕ => t ≤ mult Q α y)).card * t.choose j ≤ Nj Q j := by
  have step1 : ((Finset.range Q).filter (fun y : ℕ => t ≤ mult Q α y)).card * t.choose j ≤
      ∑ y ∈ Finset.range Q, (mult Q α y).choose j := by
    rw [Finset.card_eq_sum_ones, Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_le_sum
    intro y _
    split_ifs with h
    · simpa using Nat.choose_le_choose j h
    · exact Nat.zero_le _
  have hy_eq : ∀ y : ℕ, (mult Q α y).choose j =
      (((D Q).powersetCard j).filter
        (fun S : Finset ℕ => ∀ e ∈ S, (y : ℤ) ≡ α e [ZMOD (e : ℤ)])).card := by
    intro y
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
  have step2 : ∑ y ∈ Finset.range Q, (mult Q α y).choose j =
      ∑ S ∈ (D Q).powersetCard j,
        ((Finset.range Q).filter (fun y : ℕ => ∀ e ∈ S, (y : ℤ) ≡ α e [ZMOD (e : ℤ)])).card := by
    rw [Finset.sum_congr rfl (fun y _ => hy_eq y)]
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  calc _ ≤ _ := step1
    _ = _ := step2
    _ ≤ Nj Q j := Finset.sum_le_sum (fun S hS =>
        card_common_le Q hQ α S (Finset.mem_powersetCard.mp hS).1)

end Erdos7

/-! ### Bridge: the list sums `N2a`/`N3a` equal `Nj` (oturum L2)

Paper proof.  (i) For a valid factorisation `f` (distinct primes, exponents `≥ 1`) the list
`divList f` has no duplicates and its members are exactly the divisors of `qOf f`
(induction on `f`: `d ∣ p^k·m ⟺ d = p^i·d'`, `i ≤ k`, `d' ∣ m`; `p ∤ m` makes `(i, d')` unique).
Hence `(dList f).toFinset = D (qOf f)`.  (ii) `sum1/sum2/sum3 Q L l` are the instances
`j = 1, 2, 3` of `sumL Q L l j = Σ_{S ⊆ l, |S| = j} Q / lcm(L, S)` (recursion on `l`: subsets
avoiding / containing the head), and for `l` without duplicates this equals the `Finset` sum over
`l.toFinset.powersetCard j` (`powersetCard_succ_insert`).  With `L = 1` this is `Nj (qOf f) j`.
-/

namespace Erdos7.NjKernel

open Finset

/-- Valid factorisation list: primes with exponent `≥ 1`, pairwise distinct primes. -/
def Valid (f : List (ℕ × ℕ)) : Prop := (∀ x ∈ f, x.1.Prime ∧ 1 ≤ x.2) ∧ (f.map Prod.fst).Nodup

theorem qOf_ne_zero : ∀ f : List (ℕ × ℕ), (∀ x ∈ f, x.1.Prime) → qOf f ≠ 0
  | [], _ => by simp [qOf]
  | (p, k) :: rest, hf => by
    have hp : p.Prime := hf (p, k) List.mem_cons_self
    have ih := qOf_ne_zero rest (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    simp only [qOf]
    exact Nat.mul_ne_zero (pow_ne_zero _ hp.ne_zero) ih

theorem not_dvd_qOf (p : ℕ) (hp : p.Prime) : ∀ rest : List (ℕ × ℕ),
    (∀ x ∈ rest, x.1.Prime) → p ∉ rest.map Prod.fst → ¬ p ∣ qOf rest
  | [], _, _ => by simp [qOf, hp.ne_one]
  | (q, k) :: r, hr, hn => by
    simp only [List.map_cons, List.mem_cons, not_or] at hn
    have hq : q.Prime := hr (q, k) List.mem_cons_self
    intro h
    simp only [qOf] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h1
    · exact hn.1 ((Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h1))
    · exact not_dvd_qOf p hp r (fun x hx => hr x (List.mem_cons_of_mem _ hx)) hn.2 h1

theorem mem_divList : ∀ f : List (ℕ × ℕ), (∀ x ∈ f, x.1.Prime) →
    ∀ d, d ∈ divList f ↔ d ∣ qOf f
  | [], _, d => by simp [divList, qOf]
  | (p, k) :: rest, hf, d => by
    have hp : p.Prime := hf (p, k) List.mem_cons_self
    have ih := mem_divList rest (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    simp only [divList, qOf, powers, List.mem_flatMap, List.mem_map, List.mem_range, ih]
    constructor
    · rintro ⟨q, ⟨i, hi, rfl⟩, d', hd', rfl⟩
      exact Nat.mul_dvd_mul (Nat.pow_dvd_pow p (by omega)) hd'
    · intro hd
      obtain ⟨y, z, hy, hz, rfl⟩ := Nat.dvd_mul.mp hd
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hy
      exact ⟨p ^ i, ⟨i, by omega, rfl⟩, z, hz, rfl⟩

theorem nodup_divList : ∀ f : List (ℕ × ℕ), Valid f → (divList f).Nodup
  | [], _ => by simp [divList]
  | (p, k) :: rest, hf => by
    obtain ⟨hf1, hf2⟩ := hf
    simp only [List.map_cons] at hf2
    have hp : p.Prime := (hf1 (p, k) List.mem_cons_self).1
    have hrest : Valid rest :=
      ⟨fun x hx => hf1 x (List.mem_cons_of_mem _ hx), (List.nodup_cons.mp hf2).2⟩
    have hpn : ¬ p ∣ qOf rest :=
      not_dvd_qOf p hp rest (fun x hx => (hrest.1 x hx).1) (List.nodup_cons.mp hf2).1
    have ih := nodup_divList rest hrest
    have hmem := mem_divList rest (fun x hx => (hrest.1 x hx).1)
    rw [divList, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro q hq
      simp only [powers, List.mem_map, List.mem_range] at hq
      obtain ⟨i, _, rfl⟩ := hq
      exact ih.map (fun a b h => Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h)
    · simp only [powers]
      rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ List.pairwise_lt_range
      intro i j hij x hx1 hx2
      simp only [List.mem_map] at hx1 hx2
      obtain ⟨a, ha, rfl⟩ := hx1
      obtain ⟨b, _, hab⟩ := hx2
      have hpa : ¬ p ∣ a := fun h => hpn (h.trans ((hmem a).mp ha))
      apply hpa
      have h1 : p ^ i * a = p ^ i * (p ^ (j - i) * b) := by
        rw [← hab, ← mul_assoc, ← pow_add, Nat.add_sub_cancel' hij.le]
      rw [Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos i) h1]
      exact Dvd.dvd.mul_right (dvd_pow_self p (by omega)) b

theorem nodup_dList (f : List (ℕ × ℕ)) (hf : Valid f) : (dList f).Nodup :=
  (nodup_divList f hf).filter _

theorem toFinset_dList (f : List (ℕ × ℕ)) (hf : Valid f) : (dList f).toFinset = D (qOf f) := by
  have hQ := qOf_ne_zero f (fun x hx => (hf.1 x hx).1)
  ext d
  simp only [dList, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, D, Finset.mem_filter,
    Nat.mem_divisors, mem_divList f (fun x hx => (hf.1 x hx).1)]
  exact ⟨fun h => ⟨⟨h.1, hQ⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩

/-- `Σ_{S ⊆ l, |S| = j} Q / lcm(L, S)` by recursion on the list (subsets as sublists). -/
def sumL (Q : ℕ) : ℕ → List ℕ → ℕ → ℕ
  | L, _, 0 => Q / L
  | _, [], _ + 1 => 0
  | L, a :: l, j + 1 => sumL Q L l (j + 1) + sumL Q (Nat.lcm L a) l j

theorem sum1_eq (Q : ℕ) : ∀ (L : ℕ) (l : List ℕ), sum1 Q L l = sumL Q L l 1
  | L, [] => by simp [sum1, sumL]
  | L, c :: rest => by
    have h1 : sumL Q L (c :: rest) 1 = sumL Q L rest 1 + Q / Nat.lcm L c := by
      simp only [sumL]
    rw [sum1, h1, sum1_eq Q L rest]
    omega

theorem sum2_eq (Q : ℕ) : ∀ (L : ℕ) (l : List ℕ), sum2 Q L l = sumL Q L l 2
  | L, [] => by simp [sum2, sumL]
  | L, c :: rest => by
    have h1 : sumL Q L (c :: rest) 2 = sumL Q L rest 2 + sumL Q (Nat.lcm L c) rest 1 := rfl
    rw [sum2, h1, sum2_eq Q L rest, sum1_eq]
    omega

theorem sum3_eq (Q : ℕ) : ∀ (L : ℕ) (l : List ℕ), sum3 Q L l = sumL Q L l 3
  | L, [] => by simp [sum3, sumL]
  | L, c :: rest => by
    have h1 : sumL Q L (c :: rest) 3 = sumL Q L rest 3 + sumL Q (Nat.lcm L c) rest 2 := rfl
    rw [sum3, h1, sum3_eq Q L rest, sum2_eq]
    omega

theorem sum_powersetCard_succ_insert {β : Type*} [AddCommMonoid β] {a : ℕ} {s : Finset ℕ}
    (h : a ∉ s) (n : ℕ) (g : Finset ℕ → β) :
    ∑ t ∈ (insert a s).powersetCard (n + 1), g t =
      ∑ t ∈ s.powersetCard (n + 1), g t + ∑ t ∈ s.powersetCard n, g (insert a t) := by
  have hdisj : Disjoint (s.powersetCard (n + 1)) ((s.powersetCard n).image (insert a)) := by
    rw [Finset.disjoint_left]
    intro t ht ht'
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht'
    exact h ((Finset.mem_powersetCard.mp ht).1 (Finset.mem_insert_self a u))
  have hinj : Set.InjOn (insert a) (↑(s.powersetCard n) : Set (Finset ℕ)) := by
    intro t₁ ht₁ t₂ ht₂ heq
    have h1 : a ∉ t₁ := fun ha => h ((Finset.mem_powersetCard.mp ht₁).1 ha)
    have h2 : a ∉ t₂ := fun ha => h ((Finset.mem_powersetCard.mp ht₂).1 ha)
    rw [← Finset.erase_insert h1, ← Finset.erase_insert h2]
    exact congrArg (fun t => Finset.erase t a) heq
  rw [Finset.powersetCard_succ_insert h, Finset.sum_union hdisj, Finset.sum_image hinj]

theorem sumL_eq (Q : ℕ) : ∀ (l : List ℕ), l.Nodup → ∀ (L j : ℕ),
    sumL Q L l j = ∑ S ∈ l.toFinset.powersetCard j, Q / Nat.lcm L (S.lcm id)
  | [], _, L, 0 => by simp [sumL]
  | [], _, L, j + 1 => by
    rw [List.toFinset_nil, Finset.powersetCard_eq_empty.mpr (by simp), Finset.sum_empty]
    rfl
  | a :: l, _, L, 0 => by simp [sumL]
  | a :: l, hl, L, j + 1 => by
    have ha : a ∉ l.toFinset := by
      rw [List.mem_toFinset]; exact (List.nodup_cons.mp hl).1
    have hl' := (List.nodup_cons.mp hl).2
    rw [sumL, List.toFinset_cons, sum_powersetCard_succ_insert ha, sumL_eq Q l hl' L (j + 1),
      sumL_eq Q l hl' (Nat.lcm L a) j]
    congr 1
    refine Finset.sum_congr rfl (fun S _ => ?_)
    rw [Finset.lcm_insert, lcm_eq_nat_lcm, id, Nat.lcm_assoc]

theorem N3a_eq_Nj (f : List (ℕ × ℕ)) (hf : Valid f) : N3a f = Nj (qOf f) 3 := by
  unfold N3a Nj
  rw [sum3_eq, sumL_eq _ _ (nodup_dList f hf), toFinset_dList f hf]
  simp only [Nat.lcm_one_left]

theorem N2a_eq_Nj (f : List (ℕ × ℕ)) (hf : Valid f) : N2a f = Nj (qOf f) 2 := by
  unfold N2a Nj
  rw [sum2_eq, sumL_eq _ _ (nodup_dList f hf), toFinset_dList f hf]
  simp only [Nat.lcm_one_left]

end Erdos7.NjKernel


namespace Erdos7

/-! ### A1 end to end: moment bound at `Q' = 675675 = 3^3·5^2·7·11·13`, `t = 16`, `j = 3`

Paper proof.  `moment_bound 675675 3 16` gives `#{y : r(y) ≥ 16} · C(16, 3) ≤ N_3(675675)`;
`N_3(675675) = N3a [(3,3),(5,2),(7,1),(11,1),(13,1)] = 6929125` (bridge + kernel evaluation),
`C(16, 3) = 560`, and `6929125 / 560 = 12373.4…`, so the count is `≤ 12373`
(experiments/a1_eleme.md, critic CONFIRMED). -/

/-- `N_3(675675) = 6929125` (kernel evaluation of `N3a` + bridge `N3a_eq_Nj`). -/
theorem Nj_675675_3 : Nj 675675 3 = 6929125 := by
  have hf : NjKernel.Valid [(3,3),(5,2),(7,1),(11,1),(13,1)] := by
    refine ⟨?_, by decide⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    norm_num
  have hQ : NjKernel.qOf [(3,3),(5,2),(7,1),(11,1),(13,1)] = 675675 := by decide
  rw [← hQ, ← NjKernel.N3a_eq_Nj _ hf]
  decide +kernel

/-- A1 moment step: for every system `α` on `D 675675`, at most `12373` points `y < 675675` have
multiplicity `r(y) ≥ 16`. -/
theorem A1_moment (α : ℕ → ℤ) :
    ((Finset.range 675675).filter (fun y : ℕ => 16 ≤ mult 675675 α y)).card ≤ 12373 := by
  have hm := moment_bound 675675 3 16 (by norm_num) α
  rw [Nj_675675_3, show Nat.choose 16 3 = 560 by decide] at hm
  omega

end Erdos7
