import Erdos7.Basic

/-!
# Fiber lemma (experiments/a1_eleme.md, "Lemma 1 (lif)")

`Q = p * Q'` with `p` prime, `p ∤ Q'`.  If a `Q`-system covers `ℤ` and `y` is not covered by
the inner classes `a e (mod e)`, `e ∈ D Q'`, then at least `p` divisors `e ∣ Q'` (including
`e = 1`) satisfy `y ≡ a (p e) (mod e)`; equivalently `mult Q' (a (p * ·)) y ≥ p - 1`.
Oddness is not used.
-/

namespace Erdos7

/-
Paper proof of `fiber_card_ge`.  `p ∤ Q'` gives `Q' ≠ 0`.  For `k < p` put
`x_k = y + k Q'`; it is covered by some `d ∈ D (p Q')`.
(a) If `p ∤ d` then `d` is coprime to `p`, so `d ∣ Q'`, `d ∈ D Q'`, and `x_k ≡ y (mod Q')`
    gives `y ≡ a d (mod d)`, contradicting `hy`.  Hence `p ∣ d`, `d = p e`, `e ∣ Q'`.
(b) Reducing `x_k ≡ a (p e) (mod p e)` mod `e` (and `x_k ≡ y mod e`) puts `e` in the filter;
    reducing it mod `p` gives `x_k ≡ a (p e) (mod p)`.
(c) `k ↦ e(k)` is injective on `range p`: `e(k) = e(k')` gives `x_k ≡ x_k' (mod p)`, i.e.
    `k Q' ≡ k' Q' (mod p)`, cancel `Q'` (coprime to `p`), and `k, k' < p` give `k = k'`.
So `p = #range p ≤ #filter`.
-/
theorem fiber_card_ge {p Q' : ℕ} (hp : p.Prime) (hpQ : ¬ p ∣ Q') {a : ℕ → ℤ}
    (hcov : DivCover (p * Q') a) {y : ℤ}
    (hy : ∀ e ∈ D Q', ¬ y ≡ a e [ZMOD (e : ℤ)]) :
    p ≤ (Q'.divisors.filter (fun e : ℕ => y ≡ a (p * e) [ZMOD (e : ℤ)])).card := by
  have hQ0 : Q' ≠ 0 := by
    rintro rfl
    exact hpQ (dvd_zero p)
  have key : ∀ k : ℕ, ∃ e : ℕ,
      e ∈ Q'.divisors.filter (fun e : ℕ => y ≡ a (p * e) [ZMOD (e : ℤ)]) ∧
      (y + (k : ℤ) * (Q' : ℤ)) ≡ a (p * e) [ZMOD (p : ℤ)] := by
    intro k
    obtain ⟨d, hd, hx⟩ := hcov (y + (k : ℤ) * (Q' : ℤ))
    simp only [D, Finset.mem_filter, Nat.mem_divisors] at hd
    obtain ⟨⟨hdpQ, -⟩, hd1⟩ := hd
    have hxy : (y + (k : ℤ) * (Q' : ℤ)) ≡ y [ZMOD (Q' : ℤ)] :=
      Int.modEq_iff_dvd.mpr ⟨-(k : ℤ), by ring⟩
    by_cases hpd : p ∣ d
    · obtain ⟨e, rfl⟩ := hpd
      have heQ : e ∣ Q' := Nat.dvd_of_mul_dvd_mul_left hp.pos hdpQ
      push_cast at hx
      refine ⟨e, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨heQ, hQ0⟩, ?_⟩
        have h1 : (y + (k : ℤ) * (Q' : ℤ)) ≡ a (p * e) [ZMOD (e : ℤ)] :=
          Int.ModEq.of_mul_left (p : ℤ) hx
        have h2 : (y + (k : ℤ) * (Q' : ℤ)) ≡ y [ZMOD (e : ℤ)] :=
          Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr heQ) hxy
        exact h2.symm.trans h1
      · exact Int.ModEq.of_mul_right (e : ℤ) hx
    · exfalso
      have hcop : Nat.Coprime p d := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpd
      have hdQ : d ∣ Q' := hcop.symm.dvd_of_dvd_mul_left hdpQ
      apply hy d
      · simp only [D, Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨hdQ, hQ0⟩, hd1⟩
      · have h2 : (y + (k : ℤ) * (Q' : ℤ)) ≡ y [ZMOD (d : ℤ)] :=
          Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdQ) hxy
        exact h2.symm.trans hx
  choose f hf using key
  calc p = (Finset.range p).card := (Finset.card_range p).symm
    _ ≤ _ := by
      apply Finset.card_le_card_of_injOn f
      · intro k _
        exact (hf k).1
      · intro k hk k' hk' hkk
        simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
        have h1 := (hf k).2
        have h2 := (hf k').2
        rw [hkk] at h1
        have h3 : (y + (k : ℤ) * (Q' : ℤ)) ≡ y + (k' : ℤ) * (Q' : ℤ) [ZMOD (p : ℤ)] :=
          h1.trans h2.symm
        have h4 : ((k * Q' : ℕ) : ℤ) ≡ ((k' * Q' : ℕ) : ℤ) [ZMOD (p : ℤ)] := by
          push_cast
          exact Int.ModEq.add_left_cancel' y h3
        have h5 : k * Q' ≡ k' * Q' [MOD p] := Int.natCast_modEq_iff.mp h4
        have hcop : Nat.gcd p Q' = 1 := (Nat.Prime.coprime_iff_not_dvd hp).mpr hpQ
        have h6 : k ≡ k' [MOD p] := Nat.ModEq.cancel_right_of_coprime hcop h5
        unfold Nat.ModEq at h6
        rwa [Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hk'] at h6

/-
Paper proof of `fiber_mult_ge`.  Every divisor `e ≠ 1` of `Q'` lies in `D Q'`, so the filter
of `fiber_card_ge` is contained in `insert 1 (filter of mult)`; hence `p ≤ mult + 1`.
-/
theorem fiber_mult_ge {p Q' : ℕ} (hp : p.Prime) (hpQ : ¬ p ∣ Q') {a : ℕ → ℤ}
    (hcov : DivCover (p * Q') a) {y : ℤ}
    (hy : ∀ e ∈ D Q', ¬ y ≡ a e [ZMOD (e : ℤ)]) :
    p - 1 ≤ mult Q' (fun e => a (p * e)) y := by
  have h := fiber_card_ge hp hpQ hcov hy
  have hsub : Q'.divisors.filter (fun e : ℕ => y ≡ a (p * e) [ZMOD (e : ℤ)]) ⊆
      insert 1 ((D Q').filter (fun e : ℕ => y ≡ a (p * e) [ZMOD (e : ℤ)])) := by
    intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors] at he
    rw [Finset.mem_insert]
    by_cases h1 : e = 1
    · exact Or.inl h1
    · right
      simp only [D, Finset.mem_filter, Nat.mem_divisors]
      have : 0 < e := Nat.pos_of_dvd_of_pos he.1.1 (Nat.pos_of_ne_zero he.1.2)
      exact ⟨⟨he.1, by omega⟩, he.2⟩
  have h2 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  show p - 1 ≤ ((D Q').filter (fun e : ℕ => y ≡ a (p * e) [ZMOD (e : ℤ)])).card
  omega

/-- The fiber lemma for an uncovered point `y ∈ U Q' a`. -/
theorem fiber_mult_ge_of_mem_U {p Q' : ℕ} (hp : p.Prime) (hpQ : ¬ p ∣ Q') {a : ℕ → ℤ}
    (hcov : DivCover (p * Q') a) {y : ℕ} (hy : y ∈ U Q' a) :
    p - 1 ≤ mult Q' (fun e => a (p * e)) y :=
  fiber_mult_ge hp hpQ hcov (Finset.mem_filter.mp hy).2

/-
Paper proof of `divCover_of_isOddCovering`.  Every `n ∈ S` divides `L = S.lcm id`
(`Finset.dvd_lcm`); `L ≠ 0` since no `n ∈ S` is `0` (all `n > 1`); `L` is odd by induction on
`S` (`lcm x y ∣ x y`, a product of odd numbers is odd).  So each covering modulus `n` lies in
`D L` (`n ∣ L`, `L ≠ 0`, `1 < n`) and the covering itself is a `DivCover L`.
-/
theorem divCover_of_isOddCovering {S : Finset ℕ} {a : ℕ → ℤ} (h : IsOddCovering S a) :
    Odd (S.lcm id) ∧ DivCover (S.lcm id) a := by
  obtain ⟨hS, hcov⟩ := h
  have hne : S.lcm id ≠ 0 := by
    rw [Ne, Finset.lcm_eq_zero_iff]
    rintro ⟨n, hn, hn0⟩
    have := (hS n hn).2
    simp only [id] at hn0
    omega
  have hodd : ∀ T : Finset ℕ, (∀ n ∈ T, Odd n) → Odd (T.lcm id) := by
    intro T
    induction T using Finset.induction_on
    · intro _
      simp
    · rename_i x T hx ih
      intro hT
      rw [Finset.lcm_insert]
      have h1 : Odd x := hT x (Finset.mem_insert_self x T)
      have h2 : Odd (T.lcm id) := ih (fun n hn => hT n (Finset.mem_insert_of_mem hn))
      exact Odd.of_dvd_nat (h1.mul h2) (lcm_dvd (Dvd.intro _ rfl) (Dvd.intro_left _ rfl))
  refine ⟨hodd S (fun n hn => (hS n hn).1), ?_⟩
  intro x
  obtain ⟨n, hn, hx⟩ := hcov x
  refine ⟨n, ?_, hx⟩
  simp only [D, Finset.mem_filter, Nat.mem_divisors]
  exact ⟨⟨Finset.dvd_lcm hn, hne⟩, (hS n hn).2⟩

/-
Paper proof of `divCover_iff_range`.  (→) specialise.  (←) for `x : ℤ` put `r = x % Q`,
`0 ≤ r < Q`; `r.toNat ∈ range Q` is covered by some `d ∈ D Q`, and `d ∣ Q` gives
`x ≡ r (mod d)`.
-/
theorem divCover_iff_range {Q : ℕ} {a : ℕ → ℤ} (hQ : 0 < Q) :
    DivCover Q a ↔ ∀ x ∈ Finset.range Q, ∃ d ∈ D Q, (x : ℤ) ≡ a d [ZMOD (d : ℤ)] := by
  constructor
  · intro h x _
    exact h x
  · intro h x
    have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
    have h0 : 0 ≤ x % (Q : ℤ) := Int.emod_nonneg x hQ'.ne'
    have h1 : x % (Q : ℤ) < Q := Int.emod_lt_of_pos x hQ'
    have hcast : (((x % (Q : ℤ)).toNat : ℕ) : ℤ) = x % (Q : ℤ) := Int.toNat_of_nonneg h0
    have hlt : (x % (Q : ℤ)).toNat < Q := by
      have : (((x % (Q : ℤ)).toNat : ℕ) : ℤ) < (Q : ℤ) := by rw [hcast]; exact h1
      exact_mod_cast this
    obtain ⟨d, hd, hdx⟩ := h (x % (Q : ℤ)).toNat (Finset.mem_range.mpr hlt)
    refine ⟨d, hd, ?_⟩
    have hdQ : d ∣ Q := (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    rw [hcast] at hdx
    have hmod : x ≡ x % (Q : ℤ) [ZMOD (Q : ℤ)] := (Int.mod_modEq x Q).symm
    exact (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr hdQ) hmod).trans hdx

/-! ### Examples -/

/-- The covering of `ℤ/12`: `0 (2), 0 (3), 1 (4), 1 (6), 11 (12)` (even, but the fiber lemma
does not use oddness). -/
def a12 : ℕ → ℤ := fun d => if d = 4 ∨ d = 6 then 1 else if d = 12 then 11 else 0

theorem divCover_12 : DivCover 12 a12 :=
  (divCover_iff_range (by norm_num)).mpr (by decide)

example : U 4 a12 = {3} := by decide

/-- The threshold `p - 1 = 2` of the fiber lemma is attained (`p = 3`, `Q' = 4`, `y = 3`). -/
example : mult 4 (fun e => a12 (3 * e)) 3 = 2 := by decide

example : 3 - 1 ≤ mult 4 (fun e => a12 (3 * e)) 3 :=
  fiber_mult_ge_of_mem_U (p := 3) (Q' := 4) (by norm_num) (by decide)
    (show DivCover (3 * 4) a12 from divCover_12) (by decide)

/-
Paper proof of `not_divCover_15`.  `p = 5`, `Q' = 3`, `D 3 = {3}`.  The point
`y = (a 3 + 1) mod 3` is not in the class `a 3 (mod 3)`, so `y ∈ U 3 a`.  The fiber lemma gives
`4 ≤ mult 3 _ y ≤ #D 3 = 1`, a contradiction.
-/
theorem not_divCover_15 (a : ℕ → ℤ) : ¬ DivCover 15 a := by
  intro h
  have hD : D 3 = {3} := by decide
  have hex : ∃ y : ℕ, y ∈ U 3 a := by
    set r : ℤ := (a 3 + 1) % 3 with hr_def
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by norm_num)
    have hr3 : r < 3 := Int.emod_lt_of_pos _ (by norm_num)
    have hcast : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    refine ⟨r.toNat, ?_⟩
    simp only [U, Finset.mem_filter, Finset.mem_range, hD, Finset.mem_singleton, forall_eq,
      hcast, Nat.cast_ofNat]
    constructor
    · omega
    · intro hmod
      unfold Int.ModEq at hmod
      omega
  obtain ⟨y, hy⟩ := hex
  have h1 := fiber_mult_ge_of_mem_U (p := 5) (Q' := 3) (by norm_num) (by norm_num)
    (show DivCover (5 * 3) a from h) hy
  have h2 : mult 3 (fun e => a (5 * e)) y ≤ 1 := by
    unfold mult
    calc _ ≤ (D 3).card := Finset.card_filter_le _ _
      _ = 1 := by rw [hD]; rfl
  omega

end Erdos7
