import Erdos7.Basic

/-!
# Erdős #7: shared definitions of the lemma skeleton

All `def` / `abbrev` / `instance` declarations of `Erdos7/Skeleton.lean` (oturum L1), moved here
verbatim (text and docstrings unchanged) in oturum L2 so that several files can import them.
Definitions are `sorry`-free and computable.  Lemmas about them live in other files.
-/

namespace Erdos7

open Finset

/-! ## (ii) The `T_ext` certificate (Teorem 3c, integer form) -/

/-- `M_p = (p^{k_p} - 1)/(p - 1)` with `k_p = v_p(Q)` (exact division for `p ≥ 2`): the most
residues of `ℤ/p^{k_p}` that a `p`-tower `{a(p^e) mod p^e : 1 ≤ e ≤ k_p}` can cover. -/
def Mp (Q p : ℕ) : ℕ := (p ^ Q.factorization p - 1) / (p - 1)

/-- `K_p = p^{k_p} - M_p`: the fewest residues of `ℤ/p^{k_p}` a `p`-tower leaves uncovered. -/
def Kp (Q p : ℕ) : ℕ := p ^ Q.factorization p - Mp Q p

/-- `K = ∏_{p ∣ Q} K_p`. -/
def Kprod (Q : ℕ) : ℕ := ∏ p ∈ Q.primeFactors, Kp Q p

/-- The `T_ext` certificate (integer form of Teorem 3c):
`Q < 2K + Σ_{p ∣ Q} M_p ∏_{q ∣ Q, q ≠ p} K_q`. -/
def certT (Q : ℕ) : Prop :=
  Q < 2 * Kprod Q + ∑ p ∈ Q.primeFactors, Mp Q p * ∏ q ∈ Q.primeFactors.erase p, Kp Q q

instance : DecidablePred certT := fun Q => by unfold certT; infer_instance

/-- `F(s) = Q - ∏_p s_p + Σ_{d ∈ D Q, ω(d) ≥ 2} (∏_{p ∣ d} p^{k_p - e_p}) · ∏_{p ∣ Q, p ∤ d} s_p`
(upper bound for the number of covered residues when the `p`-towers leave `s_p` residues). -/
def Fs (Q : ℕ) (s : ℕ → ℕ) : ℤ :=
  (Q : ℤ) - ∏ p ∈ Q.primeFactors, (s p : ℤ) +
    ∑ d ∈ (D Q).filter (fun d => 2 ≤ d.primeFactors.card),
      (∏ p ∈ d.primeFactors, ((p ^ (Q.factorization p - d.factorization p) : ℕ) : ℤ)) *
        ∏ p ∈ Q.primeFactors.filter (fun p => ¬ p ∣ d), (s p : ℤ)

/-- `G(x) = ∏_{p ∈ P} (1 + x_p) - 1 - Σ_{p ∈ P} x_p` (= sum of the monomials of degree `≥ 2`). -/
def Gx (P : Finset ℕ) (x : ℕ → ℚ) : ℚ :=
  ∏ p ∈ P, (1 + x p) - 1 - ∑ p ∈ P, x p

/-- `s_p(a)`: number of residues `z ∈ [0, p^{k_p})` not covered by the `p`-tower
`{a(p^e) mod p^e : 1 ≤ e ≤ k_p}` of the system `a`. -/
def towerRest (Q p : ℕ) (a : ℕ → ℤ) : ℕ :=
  ((Finset.range (p ^ Q.factorization p)).filter (fun z : ℕ =>
    ∀ e ∈ Finset.Icc 1 (Q.factorization p),
      ¬ (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)])).card

/-! ## (iii) Canonical shape reduction (§3c (vii)) -/

/-- `x_p(k) = M/K` for `p^k`: `M = (p^k - 1)/(p - 1)`, `K = p^k - M`. -/
def xK (p k : ℕ) : ℚ :=
  (((p ^ k - 1) / (p - 1) : ℕ) : ℚ) / ((p ^ k - (p ^ k - 1) / (p - 1) : ℕ) : ℚ)

/-- `G(n) = G_{primeFactors n}(x)` with `x_p = x_p(k_p)`. -/
def Gn (n : ℕ) : ℚ := Gx n.primeFactors (fun p => xK p (n.factorization p))

/-- The `i`-th odd prime (0-indexed): `3, 5, 7, 11, …` (computable). -/
def oddPrime : ℕ → ℕ
  | 0 => 3
  | i + 1 => Nat.find (Nat.exists_infinite_primes (oddPrime i + 1))

/-- Canonical shape: replace the `i`-th smallest prime of `n` by the `i`-th odd prime, keeping
the exponents (`primeFactorsList` is sorted, so `dedup` lists the primes increasingly). -/
def canon (n : ℕ) : ℕ :=
  (n.primeFactorsList.dedup.mapIdx (fun i p => oddPrime i ^ n.factorization p)).prod

/-- The 78 odd numbers `< 10^8` on which the `T_ext` certificate is undecided
(`T_köşe ≥ n`; C scan, critic CONFIRMED).  Source: `experiments/a2_scan78.py`,
`experiments/a2_eleme.md`. -/
def list78 : List ℕ :=
  [6891885, 11486475, 12837825, 14189175, 15540525, 16081065, 16787925, 17972955, 19594575,
   20675655, 20945925, 23108085, 23648625, 24999975, 26801775, 29954925, 30405375, 34459425,
   38513475, 42567525, 43648605, 46621575, 48243195, 50363775, 50675625, 52026975, 52837785,
   53918865, 57432375, 58783725, 59053995, 59520825, 60966675, 61486425, 62026965, 62837775,
   64189125, 65270205, 66621555, 66891825, 68139225, 69324255, 70509285, 70945875, 71216145,
   72051525, 72747675, 74459385, 74999925, 75810735, 76871025, 77224455, 77702625, 79053975,
   79594515, 80405325, 82172475, 82297215, 83108025, 83939625, 84729645, 84999915, 87162075,
   88062975, 89594505, 89864775, 90135045, 91216125, 92775375, 94189095, 94999905, 95270175,
   96351255, 97972875, 98423325, 98783685, 99201375, 99324225]

/-! ## (v) Moment inequalities and `N_j` -/

/-- `N_j(Q) = Σ_{S ⊆ D Q, |S| = j} Q / lcm S`.  (Closed form via Stirling/Möbius:
`experiments/a1_moment_closed.py`, `experiments/a2_eleme.md`.) -/
def Nj (Q j : ℕ) : ℕ := ∑ S ∈ (D Q).powersetCard j, Q / S.lcm id

/-- `N_{αβγ}(Q) = Σ_{|S_r| = α, |S_c| = β, |S_m| = γ} Q / lcm(S_r ∪ S_c ∪ S_m)` (joint moment). -/
def Nabg (Q a b g : ℕ) : ℕ :=
  ∑ Sr ∈ (D Q).powersetCard a, ∑ Sc ∈ (D Q).powersetCard b, ∑ Sm ∈ (D Q).powersetCard g,
    Q / (Sr ∪ Sc ∪ Sm).lcm id

/-- `Σ_{((α,β,γ), κ) ∈ κs} κ · C(r, α) C(c, β) C(m, γ)`. -/
def kappaEval (κs : List ((ℕ × ℕ × ℕ) × ℚ)) (r c m : ℕ) : ℚ :=
  (κs.map (fun x => x.2 * ((r.choose x.1.1 * c.choose x.1.2.1 * m.choose x.1.2.2 : ℕ) : ℚ))).sum

/-- `Σ_{((α,β,γ), κ) ∈ κs} κ · N_{αβγ}(Q)`. -/
def kappaN (Q : ℕ) (κs : List ((ℕ × ℕ × ℕ) × ℚ)) : ℚ :=
  (κs.map (fun x => x.2 * (Nabg Q x.1.1 x.1.2.1 x.1.2.2 : ℚ))).sum

/-- Divisors `> 1` of `Q` as a list (trial division). -/
def DList (Q : ℕ) : List ℕ := (List.range (Q + 1)).filter (fun d => 1 < d && Q % d == 0)

/-- Insert a DP state `(size, lcm, count)`, merging equal `(size, lcm)` keys. -/
def njInsert (x : ℕ × ℕ × ℕ) : List (ℕ × ℕ × ℕ) → List (ℕ × ℕ × ℕ)
  | [] => [x]
  | y :: ys =>
    if y.1 = x.1 ∧ y.2.1 = x.2.1 then (y.1, y.2.1, y.2.2 + x.2.2) :: ys
    else y :: njInsert x ys

/-- One DP step: subsets avoiding `d` (old states) plus subsets containing `d`. -/
def njStep (j d : ℕ) (st : List (ℕ × ℕ × ℕ)) : List (ℕ × ℕ × ℕ) :=
  ((st.filter (fun x => x.1 < j)).map (fun x => (x.1 + 1, Nat.lcm x.2.1 d, x.2.2))).foldl
    (fun acc x => njInsert x acc) st

/-- Fast `N_j`: subset DP over the divisor list with states `(size ≤ j, lcm) ↦ count`. -/
def NjFast (Q j : ℕ) : ℕ :=
  (((DList Q).foldl (fun st d => njStep j d st) [(0, 1, 1)]).filter (fun x => x.1 = j)).foldl
    (fun acc x => acc + x.2.2 * (Q / x.2.1)) 0

/-! ## (vi) `T_köşe` lower bound for `|U|` -/

/-- Value of `F` at the corner `c` of the box: `s_p = K_p` for `p ∈ c`, `s_p = p^{k_p}` else. -/
def Fcorner (Q : ℕ) (c : Finset ℕ) : ℤ :=
  Fs Q (fun p => if p ∈ c then Kp Q p else p ^ Q.factorization p)

/-- `T_köşe(Q) = max` of `F` over the `2^ω` corners of the box `∏_p [K_p, p^{k_p}]`. -/
def Tkose (Q : ℕ) : ℤ := Q.primeFactors.powerset.sup' ⟨∅, Finset.empty_mem_powerset _⟩ (Fcorner Q)

/-! ## (vii) Certificates for the 78 numbers -/

/-- Grid region `{(r, c, m) : (p-1-r)^+ (q-1-c)^+ ≤ m + 1}` (`r, c, m` count `e > 1`). -/
abbrev gridRegion (p q r c m : ℕ) : Prop := (p - 1 - r) * (q - 1 - c) ≤ m + 1

end Erdos7
