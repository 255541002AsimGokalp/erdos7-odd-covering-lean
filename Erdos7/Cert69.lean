import Erdos7.FL
import Erdos7.Data78
import Erdos7.NjKernel

/-!
# Single-prime fiber certificates for 69 of the 78 numbers of `list78` (oturum L3)

For `n = p · Q'` with `p` prime, `p ∤ Q'`, `j ∈ {2, 3}`:
`N_j(Q') < (Q' - T_köşe(Q')) · C(p-1, j)` (hypothesis of `single_cert_sound`, `Skeleton.lean`).
Data: `experiments/l3_cert69.py`, log/json `experiments/logs/l3_cert69_20261130_221734.*`
(63 numbers with `j = 2`, 6 with `j = 3`; smallest margin 15030).

Paper proof of the check.  For a valid factor list `f` of `Q'`: `N_j(Q') = N2a f` / `N3a f`
(`NjKernel.N2a_eq_Nj`, `N3a_eq_Nj`, bridged by `qOf_eq_val`, `valid_iff`) and
`T_köşe(Q') = Tkose_FL f` (`Tkose_FL_eq`); the remaining integer inequality, primality of `p`,
`p ∤ Q'` and validity of `f` are one Boolean `chk`, evaluated by `decide +kernel`.
The 9 remaining numbers (`pair9`) need two-prime (grid) certificates (oturum L6).
-/

namespace Erdos7

/-! ## Bridges `NjKernel` ↔ `FL` (same definitions, different names) -/

theorem qOf_eq_val : ∀ f : FL, NjKernel.qOf f = FL.val f
  | [] => rfl
  | (p, k) :: r => by simp only [NjKernel.qOf, FL.val, qOf_eq_val r]

theorem valid_iff (f : FL) : NjKernel.Valid f ↔ FL.Valid f := Iff.rfl

/-- `N_j(f.val)` for `j ∈ {2, 3}` through the kernel-friendly direct sums. -/
theorem Nj_val_eq (f : FL) (hf : f.Valid) (j : ℕ) (hj : j = 2 ∨ j = 3) :
    Nj f.val j = if j = 2 then NjKernel.N2a f else NjKernel.N3a f := by
  have hv : NjKernel.Valid f := (valid_iff f).mpr hf
  rcases hj with rfl | rfl
  · rw [if_pos rfl, NjKernel.N2a_eq_Nj f hv, qOf_eq_val]
  · rw [if_neg (by norm_num), NjKernel.N3a_eq_Nj f hv, qOf_eq_val]

/-! ## The checker -/

/-- Boolean check of one certificate `(f, p, j)` for `n = p · f.val`. -/
def chk (x : FL × ℕ × ℕ) : Bool :=
  decide x.1.Valid && decide x.2.1.Prime && decide (x.1.val % x.2.1 ≠ 0) &&
    decide (x.2.2 = 2 ∨ x.2.2 = 3) &&
    decide (((if x.2.2 = 2 then NjKernel.N2a x.1 else NjKernel.N3a x.1 : ℕ) : ℤ) <
      ((x.1.val : ℤ) - Tkose_FL x.1) * ((x.2.1 - 1).choose x.2.2))

theorem chk_sound (x : FL × ℕ × ℕ) (h : chk x = true) :
    x.2.1.Prime ∧ ¬ x.2.1 ∣ x.1.val ∧ 0 < x.1.val ∧
      (Nj x.1.val x.2.2 : ℤ) < ((x.1.val : ℤ) - Tkose x.1.val) * ((x.2.1 - 1).choose x.2.2) := by
  simp only [chk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hv, hp⟩, hmod⟩, hj⟩, hlt⟩ := h
  refine ⟨hp, fun hd => hmod (Nat.mod_eq_zero_of_dvd hd), FL.val_pos hv, ?_⟩
  rw [Nj_val_eq x.1 hv x.2.2 hj, ← Tkose_FL_eq hv]
  exact hlt

/-! ## A1 first: `11486475 = 17 · 675675`, `j = 3` -/

/-- A1 instance: `N_3(675675) = 6929125 < 12717 · 560 = 7121520`. -/
theorem A1_cert :
    (17 : ℕ).Prime ∧ ¬ 17 ∣ (675675 : ℕ) ∧ 0 < (675675 : ℕ) ∧
      (Nj 675675 3 : ℤ) < ((675675 : ℤ) - Tkose 675675) * ((17 - 1).choose 3) := by
  have h : chk ([(3,3),(5,2),(7,1),(11,1),(13,1)], 17, 3) = true := by decide +kernel
  exact chk_sound _ h

/-! ## The 69 certificates and the 9 pair numbers -/

/-- The 9 numbers of `list78` handled by two-prime (grid) certificates (oturum L6). -/
def pair9 : List ℕ :=
  [34459425, 38513475, 43648605, 46621575, 57432375, 64189125, 72747675, 80405325, 89864775]

/-- Certificates `(factor list of Q', p, j)`, part of `cert69` (`l3_cert69.py`). -/
def cert69a : List (FL × ℕ × ℕ) := [
  ([(3,4),(5,1),(7,1),(13,1),(17,1)], 11, 2),
  ([(3,3),(5,2),(7,1),(11,1),(13,1)], 17, 3),
  ([(3,3),(5,2),(7,1),(11,1),(13,1)], 19, 3),
  ([(3,4),(5,2),(7,2),(13,1)], 11, 2),
  ([(3,3),(5,2),(7,1),(13,1),(23,1)], 11, 2),
  ([(3,3),(5,1),(7,2),(13,1),(17,1)], 11, 2),
  ([(3,3),(5,2),(7,1),(17,1),(19,1)], 11, 2),
  ([(3,3),(5,1),(7,2),(13,1),(19,1)], 11, 2),
  ([(3,3),(5,2),(7,1),(13,1),(29,1)], 11, 2),
  ([(3,5),(5,1),(7,1),(13,1),(17,1)], 11, 2),
  ([(3,3),(5,2),(7,1),(13,1),(31,1)], 11, 2),
  ([(3,5),(5,1),(7,1),(13,1),(19,1)], 11, 2),
  ([(3,3),(5,3),(7,2),(13,1)], 11, 2),
  ([(3,3),(5,2),(7,1),(13,1),(37,1)], 11, 2),
  ([(3,2),(5,2),(7,2),(13,1),(17,1)], 11, 2),
  ([(3,2),(5,2),(7,2),(13,1),(19,1)], 11, 2),
  ([(3,5),(5,3),(7,1),(13,1)], 11, 2)]

/-- Certificates `(factor list of Q', p, j)`, part of `cert69` (`l3_cert69.py`). -/
def cert69b : List (FL × ℕ × ℕ) := [
  ([(3,5),(5,2),(7,2),(13,1)], 11, 2),
  ([(3,4),(5,1),(7,2),(11,1),(13,1)], 17, 2),
  ([(3,4),(5,2),(7,1),(11,1),(19,1)], 17, 2),
  ([(3,4),(5,4),(7,1),(13,1)], 11, 2),
  ([(3,3),(5,2),(7,2),(11,2)], 13, 2),
  ([(3,3),(5,1),(7,1),(11,1),(13,1),(23,1)], 17, 3),
  ([(3,4),(5,1),(7,2),(11,1),(19,1)], 13, 2),
  ([(3,4),(5,2),(7,1),(11,1),(13,1)], 29, 3),
  ([(3,3),(5,1),(7,1),(11,1),(13,1),(23,1)], 19, 2),
  ([(3,4),(5,2),(7,1),(17,1),(19,1)], 13, 2),
  ([(3,4),(5,2),(7,1),(17,1),(23,1)], 11, 2),
  ([(3,3),(5,2),(7,2),(13,2)], 11, 2),
  ([(3,6),(5,1),(7,1),(13,1),(17,1)], 11, 2),
  ([(3,4),(5,2),(7,1),(11,1),(31,1)], 13, 2),
  ([(3,4),(5,1),(7,2),(13,1),(23,1)], 11, 2),
  ([(3,3),(5,1),(7,1),(11,1),(17,1),(29,1)], 13, 2),
  ([(3,5),(5,2),(7,1),(11,2)], 13, 2)]

/-- Certificates `(factor list of Q', p, j)`, part of `cert69` (`l3_cert69.py`). -/
def cert69c : List (FL × ℕ × ℕ) := [
  ([(3,4),(5,2),(7,1),(19,1),(23,1)], 11, 2),
  ([(3,6),(5,1),(7,1),(13,1),(19,1)], 11, 2),
  ([(3,4),(5,1),(7,2),(17,1),(19,1)], 11, 2),
  ([(3,4),(5,3),(7,2),(11,1)], 13, 2),
  ([(3,3),(5,1),(7,1),(11,1),(17,1),(31,1)], 13, 2),
  ([(3,4),(5,2),(7,1),(17,1),(23,1)], 13, 2),
  ([(3,3),(5,1),(7,1),(13,1),(19,1),(29,1)], 11, 2),
  ([(3,4),(5,2),(7,1),(13,1),(37,1)], 11, 2),
  ([(3,4),(5,1),(7,1),(11,2),(17,1)], 13, 2),
  ([(3,4),(5,2),(7,1),(17,1),(29,1)], 11, 2),
  ([(3,3),(5,1),(7,1),(17,1),(19,1),(23,1)], 11, 2),
  ([(3,3),(5,3),(7,1),(11,1),(13,1)], 23, 3),
  ([(3,5),(5,2),(7,1),(13,2)], 11, 2),
  ([(3,3),(5,1),(7,1),(13,1),(19,1),(31,1)], 11, 2),
  ([(3,4),(5,2),(7,1),(17,1),(31,1)], 11, 2),
  ([(3,4),(5,1),(7,2),(13,1),(29,1)], 11, 2),
  ([(3,4),(5,2),(7,1),(13,1),(41,1)], 11, 2),
  ([(3,3),(5,3),(7,1),(11,1),(19,1)], 17, 2)]

/-- Certificates `(factor list of Q', p, j)`, part of `cert69` (`l3_cert69.py`). -/
def cert69d : List (FL × ℕ × ℕ) := [
  ([(3,4),(5,1),(7,1),(11,2),(19,1)], 13, 2),
  ([(3,3),(5,1),(7,1),(13,1),(17,1),(37,1)], 11, 2),
  ([(3,4),(5,2),(7,1),(13,1),(43,1)], 11, 2),
  ([(3,2),(5,2),(7,1),(11,1),(13,1),(23,1)], 17, 3),
  ([(3,4),(5,1),(7,1),(13,2),(17,1)], 11, 2),
  ([(3,3),(5,1),(7,1),(13,1),(23,1),(29,1)], 11, 2),
  ([(3,6),(5,3),(7,1),(13,1)], 11, 2),
  ([(3,4),(5,3),(7,2),(17,1)], 11, 2),
  ([(3,3),(5,1),(7,1),(13,1),(17,1),(41,1)], 11, 2),
  ([(3,3),(5,1),(7,1),(13,1),(19,1),(37,1)], 11, 2),
  ([(3,4),(5,2),(7,1),(13,1),(47,1)], 11, 2),
  ([(3,3),(5,1),(7,1),(13,1),(23,1),(31,1)], 11, 2),
  ([(3,3),(5,3),(7,1),(11,1),(29,1)], 13, 2),
  ([(3,2),(5,2),(7,1),(11,1),(13,1),(23,1)], 19, 2),
  ([(3,3),(5,1),(7,1),(13,1),(17,1),(43,1)], 11, 2),
  ([(3,3),(5,3),(7,1),(17,1),(19,1)], 13, 2),
  ([(3,4),(5,2),(7,3),(13,1)], 11, 2)]

/-- The 69 single-prime certificates: `n = p · Q'`, `Q' = f.val`, entries `(f, p, j)`. -/
def cert69 : List (FL × ℕ × ℕ) := cert69a ++ cert69b ++ cert69c ++ cert69d

theorem cert69a_chk : cert69a.all chk = true := by decide +kernel

theorem cert69b_chk : cert69b.all chk = true := by decide +kernel

theorem cert69c_chk : cert69c.all chk = true := by decide +kernel

theorem cert69d_chk : cert69d.all chk = true := by decide +kernel

theorem cert69_chk : cert69.all chk = true := by
  simp only [cert69, List.all_append, cert69a_chk, cert69b_chk, cert69c_chk, cert69d_chk,
    Bool.and_self]

/-- Every certificate of `cert69` satisfies the hypotheses of `single_cert_sound`. -/
theorem cert69_sound : ∀ x ∈ cert69, x.2.1.Prime ∧ ¬ x.2.1 ∣ x.1.val ∧ 0 < x.1.val ∧
    (Nj x.1.val x.2.2 : ℤ) < ((x.1.val : ℤ) - Tkose x.1.val) * ((x.2.1 - 1).choose x.2.2) :=
  fun x hx => chk_sound x (List.all_eq_true.mp cert69_chk x hx)

/-- Every number of `list78` is `p · Q'` for a certificate of `cert69`, or lies in `pair9`. -/
theorem list78_split : ∀ n ∈ list78, (∃ x ∈ cert69, n = x.2.1 * x.1.val) ∨ n ∈ pair9 := by
  decide +kernel

/-- `cert69` and `pair9` have 69 and 9 entries. -/
theorem cert69_length : cert69.length = 69 ∧ pair9.length = 9 := by decide

end Erdos7
