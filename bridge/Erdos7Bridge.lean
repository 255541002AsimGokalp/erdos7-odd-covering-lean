import Erdos7
import FormalConjectures.ErdosProblems.«7»

/-!
# Bridge: formal-conjectures `Erdos7.erdos_7` → `Erdos7.main_theorem`

This file is not part of the `Erdos7` library and is not built by `lake build`. It imports
`Erdos7` (the root module of this repository) and `FormalConjectures.ErdosProblems.«7»` (the
formal-conjectures statement of Erdős problem 7); neither project depends on the other. It is
compiled inside a formal-conjectures checkout that pins the same Mathlib and dependency revisions,
with this repository's build directory appended to `LEAN_PATH` (see README.md, section
"Bridge to formal-conjectures").

`StrictCoveringSystem`, `CoveringSystem.modulus`, `moduli_eq_span_modulus`, `one_lt_modulus` and
`exists_modEq` are the formal-conjectures declarations
(`FormalConjecturesForMathlib/NumberTheory/CoveringSystem.lean`).
-/

namespace E7Bridge

attribute [local instance] CoveringSystem.fintypeIndex

/-- The hypothesis `hC` used below is literally the predicate inside `Erdos7.erdos_7`. -/
example : (type_of% @Erdos7.erdos_7) =
    ∃ (C : StrictCoveringSystem ℤ), ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤ := rfl

/-- An fc odd covering system gives an `Erdos7.IsOddCovering` with the moduli set
`{modulus i}` (strictness makes `i ↦ modulus i` injective). -/
theorem bridge (C : StrictCoveringSystem ℤ)
    (hC : ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤) :
    ∃ (S : Finset ℕ) (a : ℕ → ℤ), Erdos7.IsOddCovering S a ∧
      S = Finset.univ.image (fun i => C.toCoveringSystem.modulus i) := by
  classical
  have hinj : Function.Injective (fun i => C.toCoveringSystem.modulus i) := by
    intro i j hij
    apply C.injective_moduli
    rw [C.toCoveringSystem.moduli_eq_span_modulus i, C.toCoveringSystem.moduli_eq_span_modulus j]
    simp only at hij
    rw [hij]
  let a : ℕ → ℤ := fun n =>
    if h : ∃ i, C.toCoveringSystem.modulus i = n then C.residue h.choose else 0
  refine ⟨Finset.univ.image (fun i => C.toCoveringSystem.modulus i), a,
    ⟨fun n hn => ?_, fun x => ?_⟩, rfl⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hn
    refine ⟨?_, C.toCoveringSystem.one_lt_modulus i⟩
    have h2 := (hC i).1
    rw [C.toCoveringSystem.moduli_eq_span_modulus i, Ideal.span_singleton_le_span_singleton] at h2
    rw [Nat.odd_iff]
    omega
  · obtain ⟨i, hi⟩ := C.toCoveringSystem.exists_modEq x
    refine ⟨C.toCoveringSystem.modulus i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩, ?_⟩
    have hex : ∃ j, C.toCoveringSystem.modulus j = C.toCoveringSystem.modulus i := ⟨i, rfl⟩
    have hj : hex.choose = i := hinj hex.choose_spec
    simp only [a, dif_pos hex, hj]
    exact hi

/-- Every witness of `erdos_7` (an odd strict covering system of `ℤ`) has lcm of its moduli
`≥ 10^8`; uses the kernel-checked `Erdos7.main_theorem` itself, not a hypothesis. -/
theorem erdos7_lcm_bound (C : StrictCoveringSystem ℤ)
    (hC : ∀ i, ¬ C.moduli i ≤ Ideal.span {2} ∧ C.moduli i ≠ ⊤) :
    10 ^ 8 ≤ (Finset.univ : Finset C.ι).lcm (fun i => C.toCoveringSystem.modulus i) := by
  classical
  obtain ⟨S, a, hS, rfl⟩ := bridge C hC
  have := Erdos7.main_theorem _ a hS
  rwa [Finset.lcm_image] at this

#print axioms bridge
#print axioms erdos7_lcm_bound
#print axioms Erdos7.main_theorem

end E7Bridge
