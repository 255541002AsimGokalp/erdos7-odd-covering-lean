import Erdos7.Cert69

/-!
# Two-prime (grid) certificates for the 9 numbers of `pair9` (oturum L4, görev A)

For `n = p · q · Q'` (`p ≠ q` primes, `p, q ∤ Q'`) the hypotheses of `pair_cert_sound`
(`Skeleton.lean`) are checked by one Boolean `chk2` evaluated with `decide +kernel`.
Data: `experiments/l4_pair9.py`, json `experiments/logs/l4_pair9_20261201_202731.json`
(integer `K = κ · L`, `L = 2^30`; every `κ` term is pure: index `(0,0,0)` or one nonzero
coordinate `j ∈ {2, 3}`; all `K ≥ 0`).

Paper proof of the check.  `κs = Ks.map (·, K / L)`.
* `kappaEval κs r c m = evalK Ks r c m / L` (`kappaEval_toK`), `evalK` is `Σ K · C(r,a) C(c,b) C(m,g)`
  with `C(n,k) = n^{\underline k}/k!` (`ch`, cheap in the kernel).
* Box (`hpoly`): `evalK` is monotone in `m` (all `K ≥ 0`), and `gridRegion p q r c m` iff
  `m ≥ m₀(r,c) := (p-1-r)(q-1-c) - 1`; so it suffices to check `L ≤ evalK Ks r c m₀` for the
  `(N+1)²` pairs `(r, c)` with `m₀ ≤ N` (`boxChk`, `boxChk_sound`).  Outside the region the
  left side is `0 ≤ evalK / L`.
* `hκ`: all `K ≥ 0`.
* `h`: for a pure index, `Nabg Q a b g = Nj Q (a+b+g)` (`Nabg_pure`); `Nj Q 0 = Q`, and
  `Nj` for `j ∈ {2,3}` is `N2a`/`N3a` (`Nj_val_eq`); `T_köşe = Tkose_FL` (`Tkose_FL_eq`).
  Then `kappaN Q' κs = (Σ K · Nj) / L < Q' - T_köşe(Q')` is one integer inequality.
* `|D Q'| = N` through `dList` (`toFinset_dList`, `nodup_dList`).
-/

namespace Erdos7

namespace Pair9

/-- `C(n, k) = n^{\underline{k}} / k!` (cheap in the kernel for small `k`). -/
def ch (n k : ℕ) : ℕ := n.descFactorial k / k.factorial

theorem ch_eq (n k : ℕ) : ch n k = n.choose k :=
  (Nat.choose_eq_descFactorial_div_factorial n k).symm

/-- Integer κ-lists: `((α, β, γ), K)` with `κ = K / L`. -/
abbrev KL := List ((ℕ × ℕ × ℕ) × ℕ)

/-- Rational `κs` from integer `Ks` and the common denominator `L`. -/
def toK (L : ℕ) (Ks : KL) : List ((ℕ × ℕ × ℕ) × ℚ) := Ks.map (fun x => (x.1, (x.2 : ℚ) / L))

/-- `Σ K · C(r, α) C(c, β) C(m, γ)` (natural numbers). -/
def evalK (Ks : KL) (r c m : ℕ) : ℕ :=
  (Ks.map (fun x => x.2 * (ch r x.1.1 * ch c x.1.2.1 * ch m x.1.2.2))).sum

theorem kappaEval_toK (L : ℕ) (Ks : KL) (r c m : ℕ) :
    kappaEval (toK L Ks) r c m = (evalK Ks r c m : ℚ) / L := by
  induction Ks with
  | nil => simp [kappaEval, toK, evalK]
  | cons x xs ih =>
    simp only [kappaEval, toK, evalK, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    simp only [ch_eq]
    push_cast
    ring

theorem evalK_mono (Ks : KL) (r c : ℕ) {m m' : ℕ} (h : m ≤ m') :
    evalK Ks r c m ≤ evalK Ks r c m' := by
  induction Ks with
  | nil => simp [evalK]
  | cons x xs ih =>
    simp only [evalK, List.map_cons, List.sum_cons] at ih ⊢
    refine Nat.add_le_add ?_ ih
    apply Nat.mul_le_mul_left
    apply Nat.mul_le_mul_left
    rw [ch_eq, ch_eq]
    exact Nat.choose_le_choose _ h

/-- Box check: for every `r, c ≤ N` with `m₀ = (p-1-r)(q-1-c) - 1 ≤ N`, `L ≤ evalK Ks r c m₀`. -/
def boxChk (p q L N : ℕ) (Ks : KL) : Bool :=
  (List.range (N + 1)).all fun r => (List.range (N + 1)).all fun c =>
    !decide ((p - 1 - r) * (q - 1 - c) - 1 ≤ N) ||
      decide (L ≤ evalK Ks r c ((p - 1 - r) * (q - 1 - c) - 1))

theorem boxChk_sound {p q L N : ℕ} {Ks : KL} (h : boxChk p q L N Ks = true) :
    ∀ r ≤ N, ∀ c ≤ N, ∀ m ≤ N, gridRegion p q r c m → L ≤ evalK Ks r c m := by
  intro r hr c hc m hm hg
  simp only [boxChk, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq] at h
  have h1 := h r (by omega) c (by omega)
  have hm0 : (p - 1 - r) * (q - 1 - c) - 1 ≤ m := by
    unfold gridRegion at hg
    generalize (p - 1 - r) * (q - 1 - c) = P at *
    omega
  rcases h1 with h1 | h1
  · exact absurd (hm0.trans hm) h1
  · exact h1.trans (evalK_mono Ks r c hm0)

theorem Nj_zero' (Q : ℕ) : Nj Q 0 = Q := by
  simp [Nj, Finset.powersetCard_zero]

/-- A pure index: at most one coordinate is nonzero. -/
def pureB (x : ℕ × ℕ × ℕ) : Bool :=
  (x.1 == 0 && x.2.1 == 0) || (x.1 == 0 && x.2.2 == 0) || (x.2.1 == 0 && x.2.2 == 0)

theorem Nabg_pure (Q : ℕ) (x : ℕ × ℕ × ℕ) (h : pureB x = true) :
    Nabg Q x.1 x.2.1 x.2.2 = Nj Q (x.1 + x.2.1 + x.2.2) := by
  obtain ⟨a, b, g⟩ := x
  simp only [pureB, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩
  · simp [Nabg, Nj, Finset.powersetCard_zero]
  · simp [Nabg, Nj, Finset.powersetCard_zero]
  · simp [Nabg, Nj, Finset.powersetCard_zero]

/-- `N_j(f.val)` for `j ∈ {0, 2, 3}` by kernel-friendly sums. -/
def njK (f : FL) (j : ℕ) : ℕ :=
  if j = 0 then f.val else if j = 2 then NjKernel.N2a f else NjKernel.N3a f

theorem njK_eq (f : FL) (hf : f.Valid) (j : ℕ) (hj : j = 0 ∨ j = 2 ∨ j = 3) :
    njK f j = Nj f.val j := by
  rcases hj with rfl | hj
  · simp [njK, Nj_zero']
  · have h0 : j ≠ 0 := by omega
    rw [njK, if_neg h0, Nj_val_eq f hf j hj]

/-- Admissible κ index: pure, of degree `0`, `2` or `3`. -/
def idxB (y : (ℕ × ℕ × ℕ) × ℕ) : Bool :=
  pureB y.1 && decide (y.1.1 + y.1.2.1 + y.1.2.2 = 0 ∨ y.1.1 + y.1.2.1 + y.1.2.2 = 2 ∨
    y.1.1 + y.1.2.1 + y.1.2.2 = 3)

/-- `Σ K · N_{deg}(f.val)` (natural numbers). -/
def sumNj (f : FL) (Ks : KL) : ℕ :=
  (Ks.map (fun y => y.2 * njK f (y.1.1 + y.1.2.1 + y.1.2.2))).sum

theorem kappaN_toK (f : FL) (hf : f.Valid) (L : ℕ) (Ks : KL)
    (hall : ∀ y ∈ Ks, idxB y = true) :
    kappaN f.val (toK L Ks) = (sumNj f Ks : ℚ) / L := by
  induction Ks with
  | nil => simp [kappaN, toK, sumNj]
  | cons x xs ih =>
    have hx := hall x (by simp)
    have ih' := ih (fun y hy => hall y (by simp [hy]))
    simp only [idxB, Bool.and_eq_true, decide_eq_true_eq] at hx
    simp only [kappaN, toK, sumNj, List.map_cons, List.sum_cons] at ih' ⊢
    rw [ih', Nabg_pure _ _ hx.1, ← njK_eq f hf _ hx.2]
    push_cast
    ring

/-- Boolean check of one two-prime certificate `(f, p, q, L, N, Ks)` for `n = p · q · f.val`. -/
def chk2 (f : FL) (p q L N : ℕ) (Ks : KL) : Bool :=
  decide f.Valid && decide p.Prime && decide q.Prime && decide (p ≠ q) &&
    decide (f.val % p ≠ 0) && decide (f.val % q ≠ 0) && decide (0 < L) &&
    decide ((NjKernel.dList f).length = N) && Ks.all idxB && boxChk p q L N Ks &&
    decide (((sumNj f Ks : ℕ) : ℤ) < (L : ℤ) * ((f.val : ℤ) - Tkose_FL f))

theorem chk2_sound (f : FL) (p q L N : ℕ) (Ks : KL) (h : chk2 f p q L N Ks = true) :
    p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬ p ∣ f.val ∧ ¬ q ∣ f.val ∧ 0 < f.val ∧
    (∀ x ∈ toK L Ks, 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2 → 0 ≤ x.2) ∧
    (∀ r ≤ (D f.val).card, ∀ c ≤ (D f.val).card, ∀ m ≤ (D f.val).card,
      (if gridRegion p q r c m then (1 : ℚ) else 0) ≤ kappaEval (toK L Ks) r c m) ∧
    kappaN f.val (toK L Ks) < (f.val : ℚ) - Tkose f.val := by
  simp only [chk2, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, hp⟩, hq⟩, hpq⟩, hpm⟩, hqm⟩, hL⟩, hN⟩, hall⟩, hbox⟩, hlt⟩ := h
  have hv' : NjKernel.Valid f := (valid_iff f).mpr hv
  have hcard : (D f.val).card = N := by
    rw [← qOf_eq_val, ← NjKernel.toFinset_dList f hv',
      List.toFinset_card_of_nodup (NjKernel.nodup_dList f hv'), hN]
  have hLq : (0 : ℚ) < L := by exact_mod_cast hL
  refine ⟨hp, hq, hpq, fun hd => hpm (Nat.mod_eq_zero_of_dvd hd),
    fun hd => hqm (Nat.mod_eq_zero_of_dvd hd), FL.val_pos hv, ?_, ?_, ?_⟩
  · intro x hx _
    simp only [toK, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    positivity
  · intro r hr c hc m hm
    rw [hcard] at hr hc hm
    rw [kappaEval_toK]
    split_ifs with hg
    · rw [le_div_iff₀ hLq, one_mul]
      exact_mod_cast boxChk_sound hbox r hr c hc m hm hg
    · positivity
  · rw [kappaN_toK f hv L Ks (List.all_eq_true.mp hall), div_lt_iff₀ hLq, ← Tkose_FL_eq hv]
    have h' : ((sumNj f Ks : ℕ) : ℚ) < (L : ℚ) * ((f.val : ℚ) - ((Tkose_FL f : ℤ) : ℚ)) := by
      exact_mod_cast hlt
    linarith

/-- The 9 certificates `(f, p, q, L, N, Ks)`: `n = p · q · f.val`, `N = |D(f.val)|`, `L = 2^30`.
Source: `experiments/l4_pair9.py`, `experiments/logs/l4_pair9_20261201_202731.json`. -/
def pcerts : List (FL × ℕ × ℕ × ℕ × ℕ × KL) := [
  -- n = 34459425 = 17 * 13 * 155925
  ([(3,4),(5,2),(7,1),(11,1)], 17, 13, 1073741824, 59,
    [((0,0,0),124), ((0,0,2),2679727), ((0,2,0),3017509), ((0,3,0),4654617), ((3,0,0),2164840)]),
  -- n = 38513475 = 19 * 13 * 155925
  ([(3,4),(5,2),(7,1),(11,1)], 19, 13, 1073741824, 59,
    [((0,0,0),270), ((0,0,2),2407133), ((0,3,0),5536406), ((3,0,0),1483252)]),
  -- n = 43648605 = 19 * 17 * 135135
  ([(3,3),(5,1),(7,1),(11,1),(13,1)], 19, 17, 1073741824, 63,
    [((0,0,0),179), ((0,0,3),227681), ((0,3,0),2216581), ((3,0,0),1510747)]),
  -- n = 46621575 = 23 * 13 * 155925
  ([(3,4),(5,2),(7,1),(11,1)], 23, 13, 1073741824, 59,
    [((0,0,0),265), ((0,0,3),771459), ((0,3,0),5175006), ((3,0,0),771459)]),
  -- n = 57432375 = 17 * 13 * 259875
  ([(3,3),(5,3),(7,1),(11,1)], 17, 13, 1073741824, 63,
    [((0,0,0),124), ((0,0,2),2679727), ((0,2,0),3017509), ((0,3,0),4654617), ((3,0,0),2164840)]),
  -- n = 64189125 = 19 * 13 * 259875
  ([(3,3),(5,3),(7,1),(11,1)], 19, 13, 1073741824, 63,
    [((0,0,0),270), ((0,0,2),2407133), ((0,3,0),5536406), ((3,0,0),1483252)]),
  -- n = 72747675 = 19 * 17 * 225225
  ([(3,2),(5,2),(7,1),(11,1),(13,1)], 19, 17, 1073741824, 71,
    [((0,0,0),179), ((0,0,3),227681), ((0,3,0),2216581), ((3,0,0),1510747)]),
  -- n = 80405325 = 17 * 13 * 363825
  ([(3,3),(5,2),(7,2),(11,1)], 17, 13, 1073741824, 71,
    [((0,0,2),2371600), ((0,2,0),17194099), ((3,0,0),2134440)]),
  -- n = 89864775 = 19 * 13 * 363825
  ([(3,3),(5,2),(7,2),(11,1)], 19, 13, 1073741824, 71,
    [((0,0,2),2159883), ((0,2,0),16839088), ((3,0,0),1439922)])
]

/-- All 9 certificates pass `chk2` (kernel evaluation). -/
theorem pcerts_ok :
    pcerts.all (fun x => chk2 x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2) = true := by
  decide +kernel

theorem pair9_eq : pair9 = pcerts.map (fun x => x.2.1 * x.2.2.1 * x.1.val) := by
  decide +kernel

end Pair9

/-- Data for `pair9_no_cover`: every `n ∈ pair9` satisfies the hypotheses of `pair_cert_sound`
(`Skeleton.lean`) with kernel-checked two-prime certificates (`Pair9.pcerts`, `Pair9.chk2`). -/
theorem pair9_data : ∀ n ∈ pair9, ∃ p q Q' : ℕ, ∃ κs : List ((ℕ × ℕ × ℕ) × ℚ),
    n = p * q * Q' ∧ p.Prime ∧ q.Prime ∧ p ≠ q ∧ ¬ p ∣ Q' ∧ ¬ q ∣ Q' ∧ 0 < Q' ∧
    (∀ x ∈ κs, 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2 → 0 ≤ x.2) ∧
    (∀ r ≤ (D Q').card, ∀ c ≤ (D Q').card, ∀ m ≤ (D Q').card,
      (if gridRegion p q r c m then (1 : ℚ) else 0) ≤ kappaEval κs r c m) ∧
    kappaN Q' κs < (Q' : ℚ) - Tkose Q' := by
  intro n hn
  rw [Pair9.pair9_eq, List.mem_map] at hn
  obtain ⟨x, hx, rfl⟩ := hn
  have hc := List.all_eq_true.mp Pair9.pcerts_ok x hx
  obtain ⟨hp, hq, hpq, hpQ, hqQ, hQ, hκ, hpoly, h⟩ := Pair9.chk2_sound _ _ _ _ _ _ hc
  exact ⟨_, _, _, _, rfl, hp, hq, hpq, hpQ, hqQ, hQ, hκ, hpoly, h⟩

end Erdos7
