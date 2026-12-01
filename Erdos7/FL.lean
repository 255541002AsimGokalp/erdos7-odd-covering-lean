import Erdos7.Defs
import Erdos7.Corner

/-!
# Kernel-friendly factorization lists (`FL`)

Oturum L2, ajan Y (`experiments/lean_plan.md` §6 madde 1).

`Nat.primeFactors` / `Nat.factorization` do not reduce in the kernel, so `decide` cannot evaluate
`certT Q` or `Tkose Q` directly.  Here a number is given by an explicit factorization list
`f = [(p₁, k₁), …]` with `f.val = ∏ pᵢ^kᵢ`; validity (`pᵢ` prime, `kᵢ ≥ 1`, `pᵢ` distinct) is
decidable by `decide`.  The certificate `certT_FL` and the corner maximum `Tkose_FL` are computed
from the list only and are tied to `certT` / `Tkose` of `Defs.lean`:

* `FL.primeFactors_val`, `FL.factorization_val`: `f.val` has prime factors `f.map Prod.fst` and
  exponents `kᵢ`;
* `certT_FL_iff`: `certT_FL f = true ↔ certT f.val`;
* `Tkose_FL_eq_of_closed`: `Tkose_FL f = Tkose f.val`, given the closed form of `Fs` as a
  hypothesis; `Tkose_FL_eq`: the same, unconditional (hypothesis discharged by
  `Fcorner_closed` from `Erdos7/Corner.lean`).

Paper sketch.  `f.val = p^k · r.val` with `p ∉ r`; `primeFactors` and `factorization` of a
product of coprime nonzero factors split (`Nat.primeFactors_mul`, `Nat.factorization_mul`), and
`(p^k).factorization = single p k`.  On a `Nodup` list `ps`, `∏_{p ∈ ps.toFinset} = (ps.map _).prod`
and `Σ_p m_p ∏_{q ≠ p} s_q` satisfies the recursion `sumOth` (product rule).  Corners: a Finset
`c ⊆ primeFactors` corresponds to the sublist `ps.filter (· ∈ c)` and a sublist `c'` to
`c'.toFinset`; the max over `sublists` is a `foldr max`.
-/

namespace Erdos7

open Finset

/-- Factorization list `[(p, k), …]`, standing for `∏ p^k`. -/
abbrev FL := List (ℕ × ℕ)

/-- `∏ p^k` (same shape as `NjKernel.qOf`). -/
def FL.val : FL → ℕ
  | [] => 1
  | (p, k) :: r => p ^ k * FL.val r

/-- Valid factorization list: primes, exponents `≥ 1`, pairwise distinct primes. -/
def FL.Valid (f : FL) : Prop := (∀ x ∈ f, x.1.Prime ∧ 1 ≤ x.2) ∧ (f.map Prod.fst).Nodup

instance (f : FL) : Decidable f.Valid := by unfold FL.Valid; infer_instance

example : FL.Valid [(3,3),(5,2),(7,1),(11,1),(13,1)] := by decide

namespace FL

theorem Valid.cons {p k : ℕ} {r : FL} (h : Valid ((p, k) :: r)) :
    p.Prime ∧ 1 ≤ k ∧ p ∉ r.map Prod.fst ∧ Valid r := by
  obtain ⟨h1, h2⟩ := h
  simp only [List.map_cons, List.nodup_cons] at h2
  exact ⟨(h1 _ List.mem_cons_self).1, (h1 _ List.mem_cons_self).2, h2.1,
    fun x hx => h1 x (List.mem_cons_of_mem _ hx), h2.2⟩

theorem val_ne_zero {f : FL} (hf : f.Valid) : f.val ≠ 0 := by
  induction f with
  | nil => simp [val]
  | cons x r ih =>
    obtain ⟨p, k⟩ := x
    obtain ⟨hp, -, -, hr⟩ := hf.cons
    simp only [val]
    exact mul_ne_zero (pow_ne_zero _ hp.ne_zero) (ih hr)

/-- `0 < f.val` (for the `0 < Q` hypotheses of `Defs`/`Skeleton` lemmas, e.g. `Fcorner_closed`). -/
theorem val_pos {f : FL} (hf : f.Valid) : 0 < f.val := Nat.pos_of_ne_zero (val_ne_zero hf)

/-- The prime factors of `f.val` are the first components of `f`. -/
theorem primeFactors_val {f : FL} (hf : f.Valid) :
    f.val.primeFactors = (f.map Prod.fst).toFinset := by
  induction f with
  | nil => simp [val]
  | cons x r ih =>
    obtain ⟨p, k⟩ := x
    obtain ⟨hp, hk, -, hr⟩ := hf.cons
    simp only [val, List.map_cons, List.toFinset_cons]
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (val_ne_zero hr),
      Nat.primeFactors_prime_pow (by omega) hp, ih hr, Finset.insert_eq]

/-- A prime not listed in `f` does not divide `f.val`. -/
theorem factorization_val_of_notMem {f : FL} (hf : f.Valid) {p : ℕ}
    (h : p ∉ f.map Prod.fst) : f.val.factorization p = 0 := by
  rw [← Finsupp.notMem_support_iff, Nat.support_factorization, primeFactors_val hf]
  simpa using h

/-- The exponent of a listed prime. -/
theorem factorization_val {f : FL} (hf : f.Valid) {p k : ℕ} (h : (p, k) ∈ f) :
    f.val.factorization p = k := by
  induction f with
  | nil => simp at h
  | cons x r ih =>
    obtain ⟨q, j⟩ := x
    obtain ⟨hq, hj, hqr, hr⟩ := hf.cons
    simp only [val]
    rw [Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) (val_ne_zero hr), Finsupp.add_apply,
      hq.factorization_pow]
    rcases List.mem_cons.mp h with h | h
    · simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [factorization_val_of_notMem hr hqr]
      simp
    · have hpq : q ≠ p := by
        rintro rfl
        exact hqr (List.mem_map.mpr ⟨(q, k), h, rfl⟩)
      rw [ih hr h, Finsupp.single_apply, if_neg hpq]
      simp

/-- `M = (p^k - 1)/(p - 1)` for `x = (p, k)`. -/
def M (x : ℕ × ℕ) : ℕ := (x.1 ^ x.2 - 1) / (x.1 - 1)

/-- `K = p^k - M` for `x = (p, k)`. -/
def K (x : ℕ × ℕ) : ℕ := x.1 ^ x.2 - M x

theorem Mp_val {f : FL} (hf : f.Valid) {x : ℕ × ℕ} (hx : x ∈ f) : Mp f.val x.1 = M x := by
  unfold Mp M
  rw [factorization_val hf (k := x.2) (by simpa using hx)]

theorem Kp_val {f : FL} (hf : f.Valid) {x : ℕ × ℕ} (hx : x ∈ f) : Kp f.val x.1 = K x := by
  unfold Kp K
  rw [Mp_val hf hx, factorization_val hf (k := x.2) (by simpa using hx)]

theorem pow_val {f : FL} (hf : f.Valid) {x : ℕ × ℕ} (hx : x ∈ f) :
    x.1 ^ f.val.factorization x.1 = x.1 ^ x.2 := by
  rw [factorization_val hf (k := x.2) (by simpa using hx)]

end FL

/-- `Σ_i m_i ∏_{j ≠ i} s_j` for a list of pairs `(m_i, s_i)`. -/
def sumOth {R : Type*} [CommSemiring R] : List (R × R) → R
  | [] => 0
  | y :: r => y.1 * (r.map Prod.snd).prod + y.2 * sumOth r

theorem sum_toFinset_erase_prod {R : Type*} [CommSemiring R] {ps : List ℕ} (hn : ps.Nodup)
    (m s : ℕ → R) :
    ∑ p ∈ ps.toFinset, m p * ∏ q ∈ ps.toFinset.erase p, s q =
      sumOth (ps.map fun p => (m p, s p)) := by
  induction ps with
  | nil => simp [sumOth]
  | cons a t ih =>
    obtain ⟨ha, ht⟩ := List.nodup_cons.mp hn
    have haT : a ∉ t.toFinset := by simpa using ha
    rw [List.toFinset_cons, Finset.sum_insert haT, Finset.erase_insert haT]
    simp only [List.map_cons, sumOth, List.map_map]
    rw [← ih ht, List.prod_toFinset _ ht, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have hap : a ≠ p := fun h => haT (h ▸ hp)
    rw [Finset.erase_insert_of_ne hap,
      Finset.prod_insert (fun h => haT (Finset.mem_of_mem_erase h))]
    ring

/-! ## The `T_ext` certificate on a factorization list -/

/-- `certT` computed from the list: `Q < 2 ∏ K_i + Σ_i M_i ∏_{j ≠ i} K_j`. -/
def certT_FL (f : FL) : Bool :=
  decide (f.val < 2 * ((f.map fun x => (FL.M x, FL.K x)).map Prod.snd).prod +
    sumOth (f.map fun x => (FL.M x, FL.K x)))

theorem certT_FL_iff {f : FL} (hf : f.Valid) : certT_FL f = true ↔ certT f.val := by
  have hn := hf.2
  have hL : (f.map fun x => (FL.M x, FL.K x)) =
      (f.map Prod.fst).map (fun p => (Mp f.val p, Kp f.val p)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun x hx => by
      simp [FL.Mp_val hf hx, FL.Kp_val hf hx])
  unfold certT_FL certT Kprod
  rw [decide_eq_true_iff, FL.primeFactors_val hf, List.prod_toFinset _ hn,
    sum_toFinset_erase_prod hn, hL, List.map_map]
  rfl

/-! ## The corner maximum `T_köşe` on a factorization list -/

/-- Closed form of `F` at a corner, list version: `s = K` on the primes in `c`, `s = p^k` else;
`F = Q - 2 ∏ s + ∏ (s + M) - Σ_i M_i ∏_{j ≠ i} s_j`. -/
def cornerFL (f : FL) (c : List ℕ) : ℤ :=
  (f.val : ℤ) -
    2 * ((f.map fun x => ((FL.M x : ℤ), ((if x.1 ∈ c then FL.K x else x.1 ^ x.2 : ℕ) : ℤ))).map
      Prod.snd).prod +
    ((f.map fun x => ((FL.M x : ℤ), ((if x.1 ∈ c then FL.K x else x.1 ^ x.2 : ℕ) : ℤ))).map
      fun y => y.2 + y.1).prod -
    sumOth (f.map fun x => ((FL.M x : ℤ), ((if x.1 ∈ c then FL.K x else x.1 ^ x.2 : ℕ) : ℤ)))

/-- `T_köşe` from the list: max of `cornerFL` over the `2^ω` sublists of the primes. -/
def Tkose_FL (f : FL) : ℤ :=
  ((f.map Prod.fst).sublists.map (cornerFL f)).foldr max (cornerFL f [])

theorem le_foldr_max : ∀ {l : List ℤ} {b x : ℤ}, x ∈ b :: l → x ≤ l.foldr max b
  | [], b, x, h => by simp at h; simp [h]
  | a :: t, b, x, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_of_le_right (le_foldr_max List.mem_cons_self)
    · rcases List.mem_cons.mp h with rfl | h
      · exact le_max_left _ _
      · exact le_max_of_le_right (le_foldr_max (List.mem_cons_of_mem _ h))

theorem foldr_max_mem : ∀ (l : List ℤ) (b : ℤ), l.foldr max b ∈ b :: l
  | [], b => by simp
  | a :: t, b => by
    simp only [List.foldr_cons]
    rcases max_choice a (t.foldr max b) with h | h <;> rw [h]
    · simp
    · have := foldr_max_mem t b
      simp only [List.mem_cons] at this ⊢
      tauto

/-- A Finset corner `c` and a list corner `c'` with the same primes of `f` give the same value. -/
theorem Fcorner_eq_cornerFL {f : FL} (hf : f.Valid)
    (hcl : ∀ s : ℕ → ℕ, Fs f.val s = (f.val : ℤ) - 2 * ∏ p ∈ f.val.primeFactors, (s p : ℤ)
      + ∏ p ∈ f.val.primeFactors, ((s p : ℤ) + Mp f.val p)
      - ∑ p ∈ f.val.primeFactors, (Mp f.val p : ℤ) * ∏ q ∈ f.val.primeFactors.erase p, (s q : ℤ))
    {c : Finset ℕ} {c' : List ℕ} (hc : ∀ p ∈ f.map Prod.fst, p ∈ c ↔ p ∈ c') :
    Fcorner f.val c = cornerFL f c' := by
  have hn := hf.2
  have hL : (f.map Prod.fst).map (fun p => ((Mp f.val p : ℤ),
      (((if p ∈ c then Kp f.val p else p ^ f.val.factorization p) : ℕ) : ℤ))) =
      f.map fun x => ((FL.M x : ℤ), ((if x.1 ∈ c' then FL.K x else x.1 ^ x.2 : ℕ) : ℤ)) := by
    rw [List.map_map]
    refine List.map_congr_left (fun x hx => ?_)
    have hx1 : x.1 ∈ f.map Prod.fst := List.mem_map_of_mem hx
    simp only [Function.comp_apply, FL.Mp_val hf hx, FL.Kp_val hf hx, FL.pow_val hf hx,
      hc x.1 hx1]
  unfold Fcorner cornerFL
  rw [hcl, FL.primeFactors_val hf, List.prod_toFinset _ hn, List.prod_toFinset _ hn,
    sum_toFinset_erase_prod hn, ← hL]
  simp only [List.map_map]
  rfl

/-- `Tkose_FL f = Tkose f.val`, given the closed form of `Fs` (`Fcorner_closed`). -/
theorem Tkose_FL_eq_of_closed {f : FL} (hf : f.Valid)
    (hcl : ∀ s : ℕ → ℕ, Fs f.val s = (f.val : ℤ) - 2 * ∏ p ∈ f.val.primeFactors, (s p : ℤ)
      + ∏ p ∈ f.val.primeFactors, ((s p : ℤ) + Mp f.val p)
      - ∑ p ∈ f.val.primeFactors, (Mp f.val p : ℤ) * ∏ q ∈ f.val.primeFactors.erase p, (s q : ℤ)) :
    Tkose_FL f = Tkose f.val := by
  apply le_antisymm
  · have hmem := foldr_max_mem ((f.map Prod.fst).sublists.map (cornerFL f)) (cornerFL f [])
    obtain ⟨c', hc', heq⟩ : ∃ c' ∈ (f.map Prod.fst).sublists,
        ((f.map Prod.fst).sublists.map (cornerFL f)).foldr max (cornerFL f []) = cornerFL f c' := by
      rcases List.mem_cons.mp hmem with h | h
      · exact ⟨[], List.mem_sublists.mpr (List.nil_sublist _), h⟩
      · obtain ⟨c', hc', h'⟩ := List.mem_map.mp h
        exact ⟨c', hc', h'.symm⟩
    unfold Tkose_FL
    rw [heq, ← Fcorner_eq_cornerFL hf hcl (c := c'.toFinset) (fun p _ => List.mem_toFinset)]
    unfold Tkose
    apply Finset.le_sup' (Fcorner f.val)
    rw [Finset.mem_powerset, FL.primeFactors_val hf]
    intro p hp
    rw [List.mem_toFinset] at hp ⊢
    exact (List.mem_sublists.mp hc').subset hp
  · unfold Tkose
    apply Finset.sup'_le
    intro c _
    rw [Fcorner_eq_cornerFL hf hcl (c' := (f.map Prod.fst).filter (· ∈ c))
      (fun p hp => by simp [hp])]
    unfold Tkose_FL
    apply le_foldr_max
    apply List.mem_cons_of_mem
    exact List.mem_map.mpr ⟨_, List.mem_sublists.mpr List.filter_sublist, rfl⟩

/-- `Tkose_FL f = Tkose f.val` (closed form `Fcorner_closed` from `Erdos7/Corner.lean`). -/
theorem Tkose_FL_eq {f : FL} (hf : f.Valid) : Tkose_FL f = Tkose f.val :=
  Tkose_FL_eq_of_closed hf (fun s => Fcorner_closed _ (FL.val_pos hf) s)

/-! ## Kernel checks (`decide` / `decide +kernel` only)

Reference values: `experiments/l3_proof_sketch.md` §3b/§3c, `experiments/a1_eleme.md`
(`T_köşe(945) = 766`, `T_köşe(675675) = 662958`, `T_köşe(6891885) = 6891885 + 18477`); the
compiled `#eval`s of `Tkose` / `decide (certT ·)` from `Defs.lean` give the same numbers.

Kernel type-checking times (profiler, 2026-11-30): `FL.Valid` 2–4 ms; `certT_FL` 1–1.5 ms;
`Tkose_FL` 9 ms (945), 52 ms (675675), 178 ms (6891885).  Plain `decide` works for `FL.Valid`,
`certT_FL` and `Tkose_FL 945`; for `Tkose_FL 675675` it needs `maxRecDepth`, for 6891885 it fails
(max recursion), so `decide +kernel` is used for `Tkose_FL`.
-/

section Checks

example : FL.Valid [(3,3),(5,1),(7,1)] := by decide
example : FL.Valid [(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)] := by decide

example : certT_FL [(3,3),(5,1),(7,1)] = true := by decide +kernel
example : certT_FL [(3,3),(5,2),(7,1),(11,1),(13,1)] = true := by decide +kernel
example : certT_FL [(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)] = false := by decide +kernel

/- `certT` of `Defs.lean` itself, through `certT_FL_iff`. -/
example : certT 945 := (certT_FL_iff (f := [(3,3),(5,1),(7,1)]) (by decide)).mp (by decide +kernel)
example : certT 675675 :=
  (certT_FL_iff (f := [(3,3),(5,2),(7,1),(11,1),(13,1)]) (by decide)).mp (by decide +kernel)
example : ¬ certT 6891885 := fun h =>
  absurd ((certT_FL_iff (f := [(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)]) (by decide)).mpr h)
    (by decide +kernel)

example : Tkose_FL [(3,3),(5,1),(7,1)] = 766 := by decide +kernel
example : Tkose_FL [(3,3),(5,2),(7,1),(11,1),(13,1)] = 662958 := by decide +kernel
example : Tkose_FL [(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)] = 6910362 := by decide +kernel

/- `Tkose` of `Defs.lean` itself, through `Tkose_FL_eq`. -/
example : Tkose 945 = 766 := by
  have h := Tkose_FL_eq (f := [(3,3),(5,1),(7,1)]) (by decide)
  rw [show FL.val [(3,3),(5,1),(7,1)] = 945 by decide] at h
  rw [← h]
  decide +kernel
example : Tkose 675675 = 662958 := by
  have h := Tkose_FL_eq (f := [(3,3),(5,2),(7,1),(11,1),(13,1)]) (by decide)
  rw [show FL.val [(3,3),(5,2),(7,1),(11,1),(13,1)] = 675675 by decide] at h
  rw [← h]
  decide +kernel
example : Tkose 6891885 = 6891885 + 18477 := by
  have h := Tkose_FL_eq (f := [(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)]) (by decide)
  rw [show FL.val [(3,4),(5,1),(7,1),(11,1),(13,1),(17,1)] = 6891885 by decide] at h
  rw [← h]
  decide +kernel

end Checks

end Erdos7
