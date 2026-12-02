# Erdős #7: no odd covering system has lcm of moduli below 10^8

A Lean 4 / Mathlib formalization, checked by the Lean kernel, of the statement
**"every covering system of ℤ with distinct odd moduli > 1 has lcm of its moduli ≥ 10^8"**.
Erdős Problem #7 asks whether such an odd covering system exists at all; this repository proves
a lower bound on the lcm of any odd covering system.

The proof is elementary: it does not use the Shearer / Lovász Local Lemma.
- Most lcm values `Q < 10^8` are excluded by an integer "corner" certificate.
- The 78 remaining values are excluded by fiber certificates:
  - 69 with a single prime,
  - 9 with a prime pair and a joint moment bound.

All numerical certificates are checked inside the kernel with `decide +kernel`.
The proof uses no `native_decide`, no `sorry` and no custom axioms.

## Main theorem

From `Erdos7/Basic.lean` and `Erdos7/Skeleton.lean`:

```lean
namespace Erdos7

/-- The finite congruence system `{x ≡ a n (mod n) : n ∈ S}` covers `ℤ`. -/
def Covers (S : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  ∀ x : ℤ, ∃ n ∈ S, x ≡ a n [ZMOD (n : ℤ)]

/-- An odd covering system: pairwise distinct moduli (a `Finset`), every modulus odd and
`> 1`, and the congruences cover `ℤ`. -/
def IsOddCovering (S : Finset ℕ) (a : ℕ → ℤ) : Prop :=
  (∀ n ∈ S, Odd n ∧ 1 < n) ∧ Covers S a

theorem main_theorem (S : Finset ℕ) (a : ℕ → ℤ) (h : IsOddCovering S a) :
    10 ^ 8 ≤ S.lcm id
```

`#print axioms Erdos7.main_theorem` gives:

```
'Erdos7.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The check file is `../experiments/logs/l5_axioms_final_20261201.lean`; its output is in the
`.out` file next to it. It runs `#sorry_leaves` and `#print axioms` on the main theorem and
its main lemmas. Every `#sorry_leaves` list is empty.

## Building

- Toolchain: `leanprover/lean4:v4.33.1`.
- Mathlib: tag `v4.33.1` (manifest rev `0df444a360`).

```sh
lake exe cache get   # fetch Mathlib build artifacts
lake build           # builds the `Erdos7` library (root module `Erdos7.lean`)
```

Measured on the development machine (Mathlib already built), clean rebuild of this package
(2026-12-01, log `../experiments/logs/l5_clean_build_20261201.log`):
- **204 s wall-clock** (`real 203.7`, `user 239.3`, `sys 59.0`); `Build completed successfully (8729 jobs)`.
- The time is dominated by the kernel checks in `Cert69`, `Pair9` and `NjKernel`.

Per-module times printed by `lake build` in that rebuild:

| Module | Kernel-checked computation | Module time |
|---|---|---|
| `Cert69` | 69 single-prime certificates (`N_2`/`N_3` direct sums, `T_köşe`; A1 alone ≈ 5.4 s) | 102 s |
| `Pair9` | 9 two-prime certificates, one `decide +kernel` (3.1–5.1 s per certificate, ≈ 34 s total) | 38 s |
| `NjKernel` | sanity instances, e.g. `N_3(675675) = 6929125` (≈ 5 s) and `A1_moment` | 34 s |
| `Data78` | `T_köşe(n) ≥ n` for the 78 numbers (`l78_Tkose_ge`) | 19 s |
| `Basic` | none (first module importing `Mathlib`) | 16 s |
| `Shapes` | shape enumeration `gen_check` (2.9 s) and 1261 prime tuples `tuple_check` (3.3 s) | 10 s |
| other 16 modules | no heavy computation | 3.0–6.5 s each (root module `Erdos7`: 2.6 s) |

## File structure (`Erdos7/`)

| Module | Contents |
|---|---|
| `Basic` | Definitions only: `Covers`, `IsOddCovering`, `D` (divisors > 1), `DivCover` (Q-system form), `U` (uncovered set), `mult`. |
| `Defs` | Shared definitions: `Mp`, `Kp`, `certT` (integer corner certificate), `Fs`, `Gx`, `Gn`, `xK`, `towerRest`, `oddPrime`, `canon`, `list78`, `Nj`, `Nabg`, `kappaEval`, `kappaN`, `NjFast`, `Fcorner`, `Tkose`, `gridRegion`. |
| `Fiber` | Covering → `DivCover` of the lcm; single-prime fiber lemma (`mult ≥ p − 1` on `U`). |
| `NjKernel` | Kernel-friendly direct sums `N2a`/`N3a` = `N_j`, `moment_bound` (`#{r ≥ t}·C(t,j) ≤ N_j`). |
| `NabgKernel` | List form `NabgL` of the joint moment `N_{αβγ}` with bridge `NabgL_eq`, in namespace `Erdos7.NjKernel` (not used on the main path). |
| `Corner` | Closed form of `F(s)` at the box corners (`Fcorner_closed`). |
| `Algebra` | Algebra of `F(s)`, monotonicity of `G` (`Gx_mono`), tower bounds. |
| `FL` | Kernel-friendly factorization lists `FL`: `certT_FL ↔ certT`, `Tkose_FL = Tkose`. |
| `CertG` | `certT n ↔ G(n) < 1`. |
| `Data78` | The 78 undecided numbers below 10^8: factorization lists and kernel checks. |
| `Shape` | Monotonicity of `x_p(k) = M/K` in `k` and in `p`. |
| `Cert69` | Single-prime fiber certificates for 69 of the 78 numbers; `list78_split`. |
| `Union` | CRT counting; union bound `#covered ≤ F(s)` (`union_le_Fs_proof`). |
| `CardU` | `|U| ≥ Q − T_köşe(Q)` (`F` multi-affine, maximum at a corner). |
| `Grid` | Grid lemma for two-prime fibers: `(p − R)(q − C) ≤ M`. |
| `Joint` | Joint moment bound `#{G(r,c,m)} ≤ Σ κ N_{αβγ}`. |
| `Canon` | Canonical shape reduction: `canon n ≤ n` and `G(n) ≤ G(canon n)`. |
| `MomentPoly` | Polynomial moment bound `moment_bound_poly` (special case of `Joint`; not used on the main path). |
| `NjFastProof` | Correctness of the subset DP: `NjFast Q j = Nj Q j` (not used on the main path). |
| `Pair9` | Two-prime (grid) certificates for the 9 numbers of `pair9` (`pair9_data`). |
| `Shapes` | Finite check `canonical_shapes_check`: 778 canonical shapes, 26 with `G ≥ 1`, 1261 prime tuples. |
| `Skeleton` | The lemma skeleton and final assembly: `certT_sound`, `single_cert_sound`, `pair_cert_sound`, `list78_no_cover`, `no_divCover_odd_lt`, `main_theorem`. |

Outside the library: `bridge/Erdos7Bridge.lean`, the bridge to formal-conjectures (see below).

## Proof outline

1. An odd covering `(S, a)` gives a covering `Q`-system on the divisors `> 1` of
   `Q = lcm S`, with `Q` odd (`divCover_of_isOddCovering`).
2. If `certT Q` holds, no `Q`-system covers (`certT_sound`).
   - `certT Q` is the integer form of `G(Q) < 1`.
   - The proof uses the union bound and the corner maximum of `F`.
3. Otherwise `Q ∈ list78`.
   - The canonical-shape reduction leaves finitely many shapes; every such number lies in
     `list78` (`canonical_shapes_check`).
   - Conversely each of the 78 numbers fails `certT` (`list78_not_certT`).
4. Each of the 78 numbers is excluded by a fiber certificate:
   - 69 by `single_cert_sound`: `|U| ≥ Q' − T_köşe(Q')` against the moment bound `N_j / C(p−1, j)`;
   - 9 by `pair_cert_sound`: grid lemma and joint moment polynomial.

## Certificate scripts (Python, outside this repository)

The certificate data were generated by Python scripts in the parent project directory
`../experiments/`. That directory is not part of this repository. Logs are in `../experiments/logs/`.

| Script | Produces |
|---|---|
| `experiments/a2_scan78.py` | The 78 undecided numbers and the choice of single-prime or pair certificate for each. |
| `experiments/a2_fiber.py` | Fiber bounds; joint moment LP for the pair certificates (`pair_lp`, exact integer `κ·L`). |
| `experiments/l3_cert69.py` | The 69 single-prime certificates `(Q', p, j)` used in `Cert69`. |
| `experiments/l4_pair9.py` | The 9 pair certificates (`κ·L`, `L = 2^30`) used in `Pair9`, with exact checks of the Lean hypotheses. |
| `experiments/l4_shapes.py` | 778 canonical shapes, 26 with `G ≥ 1`, 1261 prime tuples, and the 78 numbers with `G ≥ 1`. |
| `experiments/l3_canonical.py` | Earlier canonical-shape scan (bound 6891885). |

Independent re-checks by a separate verifier are in `../experiments/critic/`, for example
`l3c_*` and `l4c_*`.

## Bridge to formal-conjectures

The file `bridge/Erdos7Bridge.lean` connects this result to the formal-conjectures statement
`Erdos7.erdos_7` (Erdős Problem 7).
- It is not part of the `Erdos7` library and is not built by `lake build`: it imports both
  `Erdos7` and `FormalConjectures.ErdosProblems.«7»`, and neither project depends on the other.
- It checks by `rfl` that its hypothesis is literally the predicate inside `erdos_7`.
- It proves `E7Bridge.erdos7_lcm_bound`: every `StrictCoveringSystem ℤ` whose moduli are odd and
  `≠ ⊤` (the predicate of `erdos_7`) has lcm of its moduli `≥ 10^8`.
- The proof uses `Erdos7.main_theorem` directly.
- Axioms: `[propext, Classical.choice, Quot.sound]`.

To compile it, use a formal-conjectures checkout that pins the same Mathlib and dependency
revisions (Mathlib `v4.33.1`) and has the module `FormalConjectures.ErdosProblems.«7»` built,
and append this repository's build directory to `LEAN_PATH`:

```sh
# in this repository
lake exe cache get && lake build

# in the formal-conjectures checkout
lake env sh -c 'LEAN_PATH="$LEAN_PATH:/path/to/erdos7-odd-covering-lean/.lake/build/lib/lean" \
  lean /path/to/erdos7-odd-covering-lean/bridge/Erdos7Bridge.lean'
```

We compiled it this way against formal-conjectures commit `b0b563a0` (about 34 s). The output is
the three `#print axioms` lines:

```
'E7Bridge.bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
'E7Bridge.erdos7_lcm_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
'Erdos7.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```
