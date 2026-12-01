import Erdos7.Defs
import Erdos7.Fiber
import Erdos7.NjKernel
import Erdos7.Corner
import Erdos7.Algebra
import Erdos7.CertG
import Erdos7.Shape
import Erdos7.Cert69
import Erdos7.Union
import Erdos7.CardU
import Erdos7.Grid
import Erdos7.Joint
import Erdos7.Canon
import Erdos7.MomentPoly
import Erdos7.NjFastProof
import Erdos7.Pair9
import Erdos7.Shapes

/-!
# Erdős #7: lemma skeleton for "no odd covering system has lcm `< 10^8`"

Oturum L1, parça 1 (skeleton).  Since oturum L4 every leaf is proved (no `sorry`); the leaf
proofs live in the imported files, this file assembles them.
Definitions are `sorry`-free and computable; since oturum L2 they live in `Erdos7/Defs.lean`
(proved lemmas: `Erdos7/Fiber.lean`, `Erdos7/NjKernel.lean`).

Notation (as in the experiments): `Q = ∏ p^{k_p}`, `k_p = Q.factorization p`, the primes of `Q`
are `Q.primeFactors`, and `e_p = d.factorization p` for a divisor `d ∣ Q`.

Plan of the main proof (§ (i), at the end of the file):
* an odd covering with moduli `S` gives `DivCover (S.lcm id) a` with `S.lcm id` odd;
* for odd `Q < 10^8`: either `certT Q` holds (T_ext certificate, § (ii)) and kills every
  `Q`-system, or `¬ certT Q`, then `Q ∈ list78` (§ (iii)) and the fiber certificates of
  § (iv)–(vii) kill it.
-/

namespace Erdos7

open Finset

/-! ## (ii) The `T_ext` certificate (Teorem 3c, integer form) -/

/-- Union bound (Lemma 3, inequality form, + CRT): for every system `a` on `D Q`, the number of
`y ∈ [0, Q)` covered by some class `a d mod d`, `d ∈ D Q`, is at most `F(s)` with
`s_p = towerRest Q p a`.  (Towers cover `Q - ∏ s_p`; on the CRT product set `S = ∏ S_p` a
class `d` with `ω(d) ≥ 2` meets at most `∏_{p∣d} p^{k_p-e_p} ∏_{p∤d} s_p` points.)
Source: `experiments/l3_proof_sketch.md` §3 (Lemma 3), §3b, §3c.
Zorluk: zor; proved (oturum L3) in `Erdos7/Union.lean` (`union_le_Fs_proof`: CRT product count
`card_filter_crt`, towers `card_tower_uncovered`, `ω(d) ≥ 2` classes `card_class_on_S_le`). -/
theorem union_le_Fs (Q : ℕ) (hQ : 0 < Q) (a : ℕ → ℤ) :
    (((Finset.range Q).filter (fun y : ℕ => ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)])).card : ℤ)
      ≤ Fs Q (fun p => towerRest Q p a) :=
  union_le_Fs_proof Q hQ a

/-- Teorem 3c: if `certT Q` then no `Q`-system covers `ℤ`.
Source: `experiments/l3_proof_sketch.md` §3c (Teorem 3c).
Zorluk: orta (assembly of the lemmas above + `certT_iff_G`); proved (oturum L2): a covering
covers all `Q` points, so `Q ≤ F(s)` (`union_le_Fs`); `K_p > 0`, `K_p ≤ s_p` (`towerRest_bounds`)
give `x_p(s) = M_p/s_p ≤ M_p/K_p`, hence `G(x(s)) ≤ G(n) < 1` (`Gx_mono`, `certT_iff_G`) and
`F(s) = Q + ∏ s_p · (G - 1) < Q` (`lemma5_algebra`), a contradiction. -/
theorem certT_sound (Q : ℕ) (hQ : 0 < Q) (h : certT Q) (a : ℕ → ℤ) : ¬ DivCover Q a := by
  intro hcov
  obtain ⟨s, hs⟩ : ∃ s : ℕ → ℕ, s = fun p => towerRest Q p a := ⟨_, rfl⟩
  have hK : ∀ p ∈ Q.primeFactors, 0 < Kp Q p := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    unfold Kp Mp
    have h1 : (p ^ Q.factorization p - 1) / (p - 1) ≤ p ^ Q.factorization p - 1 :=
      Nat.div_le_self _ _
    have h2 : 0 < p ^ Q.factorization p := pow_pos (by omega) _
    omega
  have hsK : ∀ p ∈ Q.primeFactors, Kp Q p ≤ s p := fun p hp => by
    rw [hs]
    exact (towerRest_bounds Q p (Nat.prime_of_mem_primeFactors hp) a).1
  have hs0 : ∀ p ∈ Q.primeFactors, 0 < s p := fun p hp => (hK p hp).trans_le (hsK p hp)
  have hall : ((Finset.range Q).filter
      (fun y : ℕ => ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)])).card = Q := by
    rw [Finset.filter_true_of_mem (fun (y : ℕ) _ => hcov (y : ℤ)), Finset.card_range]
  have hF := union_le_Fs Q hQ a
  rw [hall, ← hs] at hF
  have hFq := lemma5_algebra Q hQ s hs0
  have hG : Gx Q.primeFactors (fun p => (Mp Q p : ℚ) / s p) ≤ Gn Q := by
    unfold Gn
    apply Gx_mono
    · intro p _
      positivity
    · intro p hp
      have hx : xK p (Q.factorization p) = (Mp Q p : ℚ) / (Kp Q p : ℚ) := rfl
      rw [hx]
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr (hK p hp))
        (Nat.cast_le.mpr (hsK p hp))
  have hGn : Gn Q < 1 := (certT_iff_G Q hQ).mp h
  have hprod : 0 < ∏ p ∈ Q.primeFactors, (s p : ℚ) :=
    Finset.prod_pos (fun p hp => Nat.cast_pos.mpr (hs0 p hp))
  have hneg : Gx Q.primeFactors (fun p => (Mp Q p : ℚ) / s p) - 1 < 0 := by linarith
  have hlt : (Fs Q s : ℚ) < Q := by
    rw [hFq]
    nlinarith
  have hF' : ((Q : ℤ) : ℚ) ≤ ((Fs Q s : ℤ) : ℚ) := by exact_mod_cast hF
  push_cast at hF'
  linarith

/-! ## (iii) Canonical shape reduction (§3c (vii)) -/

/-! `xK_mono_k` ((vii)(a)) and `xK_anti_p` ((vii)(b)) are proved in `Erdos7/Shape.lean`
(oturum L2; statements as in L1, closed form `xK_eq`). -/

/-- For odd `n`, the canonical shape is not larger: `canon n ≤ n`.
Source: `experiments/l3_proof_sketch.md` §3c (vii).
Zorluk: orta; proved (oturum L3) in `Erdos7/Canon.lean` (`canon_le_proof`: `oddPrime i ≤ ps[i]`
termwise, `Nat.prod_factorization_pow_eq_self`). -/
theorem canon_le (n : ℕ) (hn : Odd n) : canon n ≤ n :=
  canon_le_proof n hn

/-- For odd `n`: `G(n) ≤ G(canon n)` (by (b), `Gx_mono` and symmetry of `G`).
Source: `experiments/l3_proof_sketch.md` §3c (vii).
Zorluk: zor; proved (oturum L3) in `Erdos7/Canon.lean` (`G_le_G_canon_proof`: both `Gn` reindexed
over `range ω` (`Gx_image`, `primeFactors_canon`, `factorization_canon`), then `Gx_mono` with
`xK_le_oddPrime` and `oddPrime_le_getElem`). -/
theorem G_le_G_canon (n : ℕ) (hn : Odd n) : Gn n ≤ Gn (canon n) :=
  G_le_G_canon_proof n hn

/-- Finite check: below `10^8` there are 778 canonical shapes, 26 of them with `G ≥ 1`;
enumerating the odd `n < 10^8` with such a shape and `G(n) ≥ 1` gives exactly `list78`.
Statement form: every odd `n < 10^8` with `G(canon n) ≥ 1` and `G(n) ≥ 1` is in `list78`.
Source: `experiments/l3_canonical.py`, `experiments/a2_scan78.py`, `experiments/l4_shapes.py`.
Zorluk: zor; proved (oturum L4) in `Erdos7/Shapes.lean` (`Shapes.canonical_shapes_check_proof`:
`oddPrime j` for `j < 8` without `Nat.find` in the kernel; product-bounded shape DFS `gen` with
completeness `mem_gen` and `gen_check` (778 shapes, 26 with `certT_FL = false`, `shape_mem`);
all 1261 increasing prime tuples of the 26 shapes with product `< 10^8` (`tup`, completeness
`mem_tup`; no pruning by `G` needed) and `tuple_check`: those with `certT_FL = false` are in
`list78`). -/
theorem canonical_shapes_check (n : ℕ) (hodd : Odd n) (hlt : n < 10 ^ 8)
    (hcan : 1 ≤ Gn (canon n)) (hG : 1 ≤ Gn n) : n ∈ list78 :=
  Shapes.canonical_shapes_check_proof n hodd hlt hcan hG

/-- Every odd `n < 10^8` on which `certT` fails is in `list78`.
Source: `experiments/l3_proof_sketch.md` §3c (vii) + `experiments/a2_scan78.py`.
Zorluk: kolay (assembly); proved from the lemmas above. -/
theorem undecided_mem_list78 (n : ℕ) (hodd : Odd n) (hlt : n < 10 ^ 8) (h : ¬ certT n) :
    n ∈ list78 := by
  have hG : 1 ≤ Gn n := not_lt.mp fun h' => h ((certT_iff_G n hodd.pos).mpr h')
  exact canonical_shapes_check n hodd hlt (hG.trans (G_le_G_canon n hodd)) hG

/-! ## (iv) Fiber and grid lemmas -/

/-- Lemma 2' (grid): `p ≠ q` primes not dividing `Q'`, the `pqQ'`-system covers `ℤ`, `y ∈ U`.
With `R, C, M` = numbers of `e ∣ Q'` (**`e = 1` included**) with `y ≡ a(pe)`, `a(qe)`,
`a(pqe) (mod e)`: `(p - R)^+ (q - C)^+ ≤ M` (rows/columns of the `p × q` fiber, `pqe`-classes
cover single points).
Source: `experiments/a2_eleme.md` Lemma 2'.
Zorluk: orta–zor; proved (oturum L3) in `Erdos7/Grid.lean` (`grid_ge_proof`: fiber points
`y + (iq + jp)Q'`, rows/columns hit by `pe`/`qe` classes, injection into the `pqe` filter). -/
theorem grid_ge {p q Q' : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) (hpQ : ¬ p ∣ Q')
    (hqQ : ¬ q ∣ Q') {a : ℕ → ℤ} (hcov : DivCover (p * q * Q') a) {y : ℕ} (hy : y ∈ U Q' a) :
    (p - (Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (p * e) [ZMOD (e : ℤ)])).card) *
      (q - (Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (q * e) [ZMOD (e : ℤ)])).card) ≤
      (Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ a (p * q * e) [ZMOD (e : ℤ)])).card :=
  grid_ge_proof hp hq hpq hpQ hqQ hcov hy

/-! ## (v) Moment inequalities and `N_j` -/

/-- Polynomial moment bound: if `1[r ≥ t] ≤ Σ_{j ≤ J} c_j C(r, j)` for all `r ≤ |D Q|` and
`c_j ≥ 0` for `2 ≤ j ≤ J`, then `#{y < Q : r(y) ≥ t} ≤ c_0 Q + c_1 Σ_{e ∈ D Q} Q/e +
Σ_{2 ≤ j ≤ J} c_j N_j` (the `j = 0, 1` moments are exact, so `c_0, c_1` may be negative;
`1 ≤ J` is needed for the `c_1` term).
Source: `experiments/a1_eleme.md` Lemma 3 (LP form).
Zorluk: orta; proved (oturum L4) in `Erdos7/MomentPoly.lean` (`moment_bound_poly_proof`:
`joint_moment_bound_proof` with `κs = [((j,0,0), c j)]`, `Nabg Q j 0 0 = Nj Q j`, `Nj Q 0 = Q`,
`Nj Q 1 = Σ_{e ∈ D Q} Q/e`). -/
theorem moment_bound_poly (Q t J : ℕ) (hQ : 0 < Q) (hJ : 1 ≤ J) (α : ℕ → ℤ) (c : ℕ → ℚ)
    (hc : ∀ j, 2 ≤ j → j ≤ J → 0 ≤ c j)
    (hpoly : ∀ r ≤ (D Q).card,
      (if t ≤ r then (1 : ℚ) else 0) ≤ ∑ j ∈ Finset.range (J + 1), c j * (r.choose j : ℚ)) :
    (((Finset.range Q).filter (fun y : ℕ => t ≤ mult Q α y)).card : ℚ) ≤
      c 0 * Q + c 1 * ∑ e ∈ D Q, ((Q / e : ℕ) : ℚ) +
        ∑ j ∈ Finset.Icc 2 J, c j * (Nj Q j : ℚ) :=
  moment_bound_poly_proof Q t J hQ hJ α c hc hpoly

/-- Joint moment bound for three systems `αR, αC, αM` on `D Q`: if
`1_G(r, c, m) ≤ Σ κ C(r,α) C(c,β) C(m,γ)` on `[0, |D Q|]^3` and `κ ≥ 0` on the entries of degree
`α + β + γ ≥ 2` (degree `≤ 1` moments are exact), then `#{y < Q : G(r(y), c(y), m(y))} ≤
Σ κ N_{αβγ}(Q)`.
Source: `experiments/a2_eleme.md` (ortak moment LP).
Zorluk: orta–zor; proved (oturum L3) in `Erdos7/Joint.lean` (`joint_moment_bound_proof`:
`jointMoment_le` (`≤ N_{αβγ}`) and `jointMoment_eq_of_deg_le_one` (equality in degree `≤ 1`)). -/
theorem joint_moment_bound (Q : ℕ) (hQ : 0 < Q) (αR αC αM : ℕ → ℤ)
    (κs : List ((ℕ × ℕ × ℕ) × ℚ))
    (hκ : ∀ x ∈ κs, 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2 → 0 ≤ x.2)
    (G : ℕ → ℕ → ℕ → Prop) [∀ r c m, Decidable (G r c m)]
    (hpoly : ∀ r ≤ (D Q).card, ∀ c ≤ (D Q).card, ∀ m ≤ (D Q).card,
      (if G r c m then (1 : ℚ) else 0) ≤ kappaEval κs r c m) :
    (((Finset.range Q).filter (fun y : ℕ =>
        G (mult Q αR y) (mult Q αC y) (mult Q αM y))).card : ℚ) ≤ kappaN Q κs :=
  joint_moment_bound_proof Q hQ αR αC αM κs hκ G hpoly

/-- The DP computes `N_j`.  (Alternative: closed form
`∏_p Σ_m ((m+1)^j - m^j) p^{-m}` + Stirling/Möbius correction, `experiments/a1_moment_closed.py`.)
Source: `experiments/a1_fiber.py`, `experiments/a2_fiber.py`.
Zorluk: zor; proved (oturum L4) in `Erdos7/NjFastProof.lean` (`NjFast_eq_proof`: the DP state
list keeps `Σ count · g(size, lcm)` for every `g` (`stSum`; key uniqueness not needed), invariant
over the divisor list via `Finset.sum_powerset_insert`). -/
theorem NjFast_eq (Q j : ℕ) : NjFast Q j = Nj Q j :=
  NjFast_eq_proof Q j

/-! ## (vi) `T_köşe` lower bound for `|U|` -/

/-- `|U(Q, a)| ≥ Q - T_köşe(Q)` for every system (`union_le_Fs`, `towerRest_bounds`, and `F`
multi-affine in `s`, so its max over the box is at a corner).
Source: `experiments/l3_proof_sketch.md` §3c (köşe sertifikası), `experiments/a1_eleme.md`.
Zorluk: orta; proved (oturum L3): `card_U_ge_of_union` (`Erdos7/CardU.lean`; `Fs_le_Tkose`:
`F` affine in each `s_p`, induction over the free coordinates) + `union_le_Fs`. -/
theorem card_U_ge (Q : ℕ) (hQ : 0 < Q) (a : ℕ → ℤ) : (Q : ℤ) - Tkose Q ≤ (U Q a).card :=
  card_U_ge_of_union Q hQ a (union_le_Fs Q hQ a)

/-! ## (vii) Certificates for the 78 numbers -/

/-- Single-prime fiber certificate: `Q = p Q'`, `p ∤ Q'`; if
`N_j(Q') < (Q' - T_köşe(Q')) · C(p - 1, j)` then no `pQ'`-system covers `ℤ`
(`|U| ≥ Q' - T_köşe` vs `|U| ≤ #{r ≥ p - 1} ≤ N_j / C(p - 1, j)`).
Example: `11486475 = 17 · 675675`, `j = 3`: `N_3(675675) = 6929125`, `C(16,3) = 560`,
`Q' - T_köşe = 675675 - 662958 = 12717`, `12717 · 560 = 7121520 > 6929125`.
Source: `experiments/a1_eleme.md` (Lemma 1 + Lemma 3), `experiments/a1_fiber.py`.
Zorluk: kolay (assembly); proved (oturum L2) from `fiber_mult_ge_of_mem_U`, `moment_bound`,
`card_U_ge`: a covering gives `U ⊆ {r ≥ p - 1}`, so
`(Q' - T_köşe) · C(p-1, j) ≤ |U| · C(p-1, j) ≤ #{r ≥ p-1} · C(p-1, j) ≤ N_j(Q')`. -/
theorem single_cert_sound (p Q' j : ℕ) (hp : p.Prime) (hpQ : ¬ p ∣ Q') (hQ' : 0 < Q')
    (h : (Nj Q' j : ℤ) < ((Q' : ℤ) - Tkose Q') * ((p - 1).choose j)) (a : ℕ → ℤ) :
    ¬ DivCover (p * Q') a := by
  intro hcov
  have hsub : U Q' a ⊆
      (Finset.range Q').filter (fun y : ℕ => p - 1 ≤ mult Q' (fun e => a (p * e)) y) := by
    intro y hy
    rw [Finset.mem_filter]
    exact ⟨(Finset.mem_filter.mp hy).1, fiber_mult_ge_of_mem_U hp hpQ hcov hy⟩
  have h1 := Finset.card_le_card hsub
  have h2 := moment_bound Q' j (p - 1) hQ' (fun e => a (p * e))
  have h3 := card_U_ge Q' hQ' a
  have h4 : (((U Q' a).card : ℕ) : ℤ) * (((p - 1).choose j : ℕ) : ℤ) ≤ (Nj Q' j : ℤ) := by
    exact_mod_cast (Nat.mul_le_mul_right _ h1).trans h2
  have h5 : ((Q' : ℤ) - Tkose Q') * (((p - 1).choose j : ℕ) : ℤ) ≤
      (((U Q' a).card : ℕ) : ℤ) * (((p - 1).choose j : ℕ) : ℤ) :=
    mul_le_mul_of_nonneg_right h3 (Int.natCast_nonneg _)
  linarith

/-- Two-prime fiber certificate: `Q = p q Q'`; if the polynomial `Σ κ C(r,α)C(c,β)C(m,γ)`
dominates the indicator of the grid region and `Σ κ N_{αβγ}(Q') < Q' - T_köşe(Q')`, then no
`pqQ'`-system covers `ℤ` (`grid_ge` + `joint_moment_bound` + `card_U_ge`).
Source: `experiments/a2_eleme.md` Lemma 2' + ortak moment, `experiments/a2_fiber.py`.
Zorluk: kolay–orta (assembly); proved (oturum L2): with `R ≤ r + 1`, `C ≤ c + 1`, `M ≤ m + 1`
(the divisor `e = 1` adds at most one), `grid_ge` gives `U ⊆ {gridRegion p q r c m}`, then
`Q' - T_köşe ≤ |U| ≤ Σ κ N_{αβγ}` (`card_U_ge`, `joint_moment_bound`) contradicts `h`. -/
theorem pair_cert_sound (p q Q' : ℕ) (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hpQ : ¬ p ∣ Q') (hqQ : ¬ q ∣ Q') (hQ' : 0 < Q') (κs : List ((ℕ × ℕ × ℕ) × ℚ))
    (hκ : ∀ x ∈ κs, 2 ≤ x.1.1 + x.1.2.1 + x.1.2.2 → 0 ≤ x.2)
    (hpoly : ∀ r ≤ (D Q').card, ∀ c ≤ (D Q').card, ∀ m ≤ (D Q').card,
      (if gridRegion p q r c m then (1 : ℚ) else 0) ≤ kappaEval κs r c m)
    (h : kappaN Q' κs < (Q' : ℚ) - Tkose Q') (a : ℕ → ℤ) :
    ¬ DivCover (p * q * Q') a := by
  intro hcov
  have hcnt : ∀ (α : ℕ → ℤ) (y : ℕ),
      (Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ α e [ZMOD (e : ℤ)])).card ≤
        mult Q' α y + 1 := by
    intro α y
    have hsub : Q'.divisors.filter (fun e : ℕ => (y : ℤ) ≡ α e [ZMOD (e : ℤ)]) ⊆
        insert 1 ((D Q').filter (fun e : ℕ => (y : ℤ) ≡ α e [ZMOD (e : ℤ)])) := by
      intro e he
      rw [Finset.mem_filter, Nat.mem_divisors] at he
      rcases Nat.lt_or_ge 1 e with h1 | h1
      · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr he.1, h1⟩, he.2⟩)
      · have he0 : e ≠ 0 := by
          rintro rfl
          exact he.1.2 (Nat.eq_zero_of_zero_dvd he.1.1)
        have he1 : e = 1 := by omega
        rw [he1]
        exact Finset.mem_insert_self _ _
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have hsub : U Q' a ⊆ (Finset.range Q').filter (fun y : ℕ =>
      gridRegion p q (mult Q' (fun e => a (p * e)) y) (mult Q' (fun e => a (q * e)) y)
        (mult Q' (fun e => a (p * q * e)) y)) := by
    intro y hy
    rw [Finset.mem_filter]
    refine ⟨(Finset.mem_filter.mp hy).1, ?_⟩
    have hg := grid_ge hp hq hpq hpQ hqQ hcov hy
    have hR := hcnt (fun e => a (p * e)) y
    have hC := hcnt (fun e => a (q * e)) y
    have hM := hcnt (fun e => a (p * q * e)) y
    exact (Nat.mul_le_mul (by omega) (by omega)).trans (hg.trans hM)
  have h1 := Finset.card_le_card hsub
  have h2 := joint_moment_bound Q' hQ' (fun e => a (p * e)) (fun e => a (q * e))
    (fun e => a (p * q * e)) κs hκ (gridRegion p q) hpoly
  have h3 := card_U_ge Q' hQ' a
  have h4 : ((U Q' a).card : ℚ) ≤ kappaN Q' κs := le_trans (Nat.cast_le.mpr h1) h2
  have h5 : (((Q' : ℤ) - Tkose Q' : ℤ) : ℚ) ≤ (((U Q' a).card : ℤ) : ℚ) := by exact_mod_cast h3
  push_cast at h5
  linarith

/-- The 9 two-prime (grid) certificates: `pair9` = 34459425, 38513475, 43648605,
46621575, 57432375, 64189125, 72747675, 80405325, 89864775, by `pair_cert_sound`; rational `κ`,
integer checks.  Source: `experiments/a2_scan78.py`, `experiments/a2_eleme.md`,
`experiments/l4_pair9.py` (log/json `experiments/logs/l4_pair9_20261201_202731.*`).
Zorluk: zor; proved (oturum L4): the data theorem `pair9_data` (`Erdos7/Pair9.lean`; Boolean
checker `chk2` + `chk2_sound`, one `decide +kernel` for the 9 certificates, ~34 s; all `κ` are
pure terms, so `kappaN` needs only `N_2`, `N_3`, `Q'`; box check `O(N²)` by monotonicity in `m`)
+ `pair_cert_sound`. -/
theorem pair9_no_cover : ∀ n ∈ pair9, ∀ a : ℕ → ℤ, ¬ DivCover n a := by
  intro n hn a
  obtain ⟨p, q, Q', κs, rfl, hp, hq, hpq, hpQ, hqQ, hQ', hκ, hpoly, h⟩ := pair9_data n hn
  exact pair_cert_sound p q Q' hp hq hpq hpQ hqQ hQ' κs hκ hpoly h a

/-- None of the 78 undecided numbers carries a covering `Q`-system: 69 by `single_cert_sound`
with the kernel-checked certificates `cert69` (`Erdos7/Cert69.lean`, oturum L3: `cert69_sound`,
`list78_split`), 9 (`pair9`) by the leaf `pair9_no_cover`.
Source: `experiments/l3_cert69.py`, `experiments/a2_scan78.py`, `experiments/a2_eleme.md`.
Zorluk: kolay (assembly); proved (oturum L3); `pair9_no_cover` proved in oturum L4. -/
theorem list78_no_cover : ∀ n ∈ list78, ∀ a : ℕ → ℤ, ¬ DivCover n a := by
  intro n hn a
  rcases list78_split n hn with ⟨x, hx, rfl⟩ | h9
  · obtain ⟨hp, hpQ, hQ, h⟩ := cert69_sound x hx
    exact single_cert_sound x.2.1 x.1.val x.2.2 hp hpQ hQ h a
  · exact pair9_no_cover n h9 a

/-! ## (i) Main theorem and reduction -/

/-- No odd `Q < 10^8` carries a covering `Q`-system: `certT Q` (Teorem 3c) or `Q ∈ list78`.
Source: `experiments/a2_eleme.md`, CLAUDE.md Durum (A2).
Zorluk: kolay (assembly); proved from `certT_sound`, `undecided_mem_list78`, `list78_no_cover`. -/
theorem no_divCover_odd_lt (Q : ℕ) (hodd : Odd Q) (hlt : Q < 10 ^ 8) (a : ℕ → ℤ) :
    ¬ DivCover Q a := by
  by_cases hc : certT Q
  · exact certT_sound Q hodd.pos hc a
  · exact list78_no_cover Q (undecided_mem_list78 Q hodd hlt hc) a

/-- Main theorem: every odd covering system has `lcm` of its moduli `≥ 10^8`.
Proof: `divCover_of_isOddCovering` gives `Odd Q ∧ DivCover Q a` for `Q = S.lcm id`;
if `Q < 10^8`, `no_divCover_odd_lt` contradicts `DivCover Q a`.
Source: oturum A2 (`experiments/a2_eleme.md`).
Zorluk: kolay; proved. -/
theorem main_theorem (S : Finset ℕ) (a : ℕ → ℤ) (h : IsOddCovering S a) :
    10 ^ 8 ≤ S.lcm id := by
  obtain ⟨hodd, hcov⟩ := divCover_of_isOddCovering h
  by_contra hlt
  exact no_divCover_odd_lt _ hodd (not_le.mp hlt) a hcov

/-! ## Sanity checks (commented out)

`decide` cannot evaluate `certT` in the kernel: `Nat.primeFactors` / `Nat.factorization` go
through well-founded recursion (`minFac`) and `padicValNat`; `decide` reports a stuck instance,
`decide +kernel` did not finish in 60 s.  Needs a kernel-friendly factorization (e.g. a
certificate `Q = ∏ p^k` checked by `norm_num`) — solved in oturum L2: `Erdos7/FL.lean`
(`certT_FL_iff`, `Tkose_FL_eq`; `decide +kernel` on the list form, milliseconds) and
`Erdos7/Data78.lean` (`list78_not_certT`, `l78_Tkose_ge`).

```
example : certT 945 := by decide        -- stuck (T_ext(945) = 766 < 945)
example : ¬ certT 6891885 := by decide  -- stuck
```

Compiled `#eval` results (2026-11-30, match the experiments):
`decide (certT 945) = true`, `decide (certT 6891885) = false`, `list78.length = 78`,
`(list78.filter (certT ·)).length = 0`, `Tkose 945 = 766`, `Tkose 675675 = 662958`,
`NjFast 675675 3 = 6929125`, `canon 11486475 = 11486475`, `canon 6891885 = 6891885`,
`canon 385 = 105`.
-/

end Erdos7
