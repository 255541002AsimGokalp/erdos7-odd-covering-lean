import Mathlib

/-!
# Erdős #7 (odd covering systems): basic definitions

Spec for the formalization of "no odd covering system has lcm of moduli `< 10^8`"
(plan: `experiments/lean_plan.md`).  This file holds only definitions; lemmas live in
other files.  Do not change a definition here without re-running the critic check.

Conventions
* A congruence system is a `Finset ℕ` of moduli `S` plus a residue function `a : ℕ → ℤ`;
  modulus `n ∈ S` carries the class `a n (mod n)`.  One residue per modulus, so the moduli
  are pairwise distinct by construction (values of `a` off `S` are irrelevant).
* Congruences are `Int.ModEq` with the modulus cast `ℕ → ℤ`.
-/

namespace Erdos7

/-- The finite congruence system `{x ≡ a n (mod n) : n ∈ S}` covers `ℤ`. -/
def Covers (S : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]

/-- An *odd covering system*: pairwise distinct moduli (a `Finset`), every modulus odd and
`> 1`, and the congruences cover `ℤ`. -/
def IsOddCovering (S : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ n ∈ S, Odd n ∧ 1 < n) ∧ Covers S a

/-- The divisors `> 1` of `Q` (the admissible moduli of a `Q`-system). -/
def D (Q : ℕ) : Finset ℕ := Q.divisors.filter (1 < ·)

/-- `Q`-system form of a covering: a residue `a d` for every divisor `d > 1` of `Q`
(moduli not used by a given covering may carry arbitrary residues), and these classes
cover `ℤ`.  For odd `Q` all these moduli are odd. -/
def DivCover (Q : ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, ∃ d ∈ D Q, x ≡ a d [ZMOD (d : ℤ)]

/-- Uncovered set of the inner system on `ℤ/Q'`: representatives `y ∈ [0, Q')` lying in no
class `a e (mod e)` with `e ∈ D Q'`. -/
def U (Q' : ℕ) (a : ℕ → ℤ) : Finset ℕ :=
  (Finset.range Q').filter (fun y : ℕ => ∀ e ∈ D Q', ¬ (y : ℤ) ≡ a e [ZMOD (e : ℤ)])

/-- Multiplicity `r(y) = #{e ∈ D Q' : y ≡ α e (mod e)}` of a system `α` on `D Q'`
(the divisor `e = 1` is *not* counted). -/
def mult (Q' : ℕ) (α : ℕ → ℤ) (y : ℤ) : ℕ :=
  ((D Q').filter (fun e : ℕ => y ≡ α e [ZMOD (e : ℤ)])).card

end Erdos7
