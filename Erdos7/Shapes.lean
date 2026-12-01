import Erdos7.Defs
import Erdos7.FL
import Erdos7.Canon
import Erdos7.CertG

/-!
# Erdős #7 (oturum L4, görev B): shape level of `canonical_shapes_check`

## Paper sketch
Let `n` be odd, `n < 10^8`, `ks = shapeOf n` (exponents of `n` in increasing prime order, so
every entry is `≥ 1`).
(1) `oddPrime j = op j` for `j < 8`, where `op` is the table `[3,5,7,11,13,17,19,23]`
    (`op j = 3` beyond, a lower bound for `oddPrime j`): `oddPrime_step` + gap checks.
(2) `pv 0 ks := ∏_j op j ^ ks[j] ≤ canon n ≤ n < 10^8` (`pv_le_canon`, `canon_le_proof`);
    since `op ≥ 3` and `ks[j] ≥ 1`, `3^|ks| ≤ pv 0 ks`, so `|ks| ≤ 17`.
(3) `gen 17 0 1` (product-bounded DFS over exponent lists) contains every such `ks`
    (`mem_gen`).
(4) Kernel check (`gen_check`, `decide +kernel`): for every `ks ∈ gen 17 0 1`:
    `|ks| ≤ 7`, `cfl 0 ks` is a valid factorization list, and
    `certT_FL (cfl 0 ks) = false → ks ∈ shapes26`.
(5) With `|ks| ≤ 7`, `canon n = pv 0 ks = (cfl 0 ks).val` (`canon_eq_pv`), so
    `1 ≤ Gn (canon n)` ⟹ `¬ certT (canon n)` (`certT_iff_G`) ⟹
    `certT_FL (cfl 0 ks) = false` (`certT_FL_iff`) ⟹ `ks ∈ shapes26`.
(6) Prime-tuple level (`canonical_shapes_check_proof`, the Skeleton leaf with the same
    statement): `nFL n` (primes of `n` increasing, with exponents) has `val = n`, is valid, and
    lies in `tup (shapeOf n) 2 1` (`mem_tup`: unpruned DFS over increasing primes `> 2` with
    `acc · p^(k + Σ rest) < 10^8`, sound since later primes are larger, `pow_sum_le_val`).
    No monotonicity of `G` in the primes is needed: the kernel check `tuple_check` runs over
    all 1261 tuples of the 26 shapes; `1 ≤ Gn n` ⟹ `certT_FL (nFL n) = false` ⟹ `n ∈ list78`
    (exactly 78 tuples fail, = `list78`; `experiments/l4_shapes.py`).
Kernel: `gen_check` 2.9 s, `tuple_check` 3.3 s; whole file ~9 s.
-/

namespace Erdos7
namespace Shapes

/-- The first eight odd primes; `3` beyond index `7` (a lower bound for `oddPrime`). -/
def op (j : ℕ) : ℕ := [3, 5, 7, 11, 13, 17, 19, 23].getD j 3

theorem three_le_op (j : ℕ) : 3 ≤ op j := by
  rcases lt_or_ge j 8 with h | h
  · interval_cases j <;> decide
  · unfold op
    rw [List.getD_eq_default _ _ (by simpa using h)]

theorem oddPrime_step (i p q : ℕ) (hi : oddPrime i = p) (hq : q.Prime) (hpq : p < q)
    (hgap : ∀ r, p < r → r < q → ¬ r.Prime) : oddPrime (i + 1) = q := by
  have h1 := oddPrime_succ_le i q hq (hi ▸ hpq)
  have h2 : p < oddPrime (i + 1) := hi ▸ oddPrime_lt_succ i
  have h3 := oddPrime_prime (i + 1)
  by_contra hne
  exact hgap _ h2 (lt_of_le_of_ne h1 hne) h3

theorem oddPrime_1 : oddPrime 1 = 5 :=
  oddPrime_step 0 3 5 rfl (by norm_num) (by norm_num) (by intro r h1 h2; interval_cases r; norm_num)
theorem oddPrime_2 : oddPrime 2 = 7 :=
  oddPrime_step 1 5 7 oddPrime_1 (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r; norm_num)
theorem oddPrime_3 : oddPrime 3 = 11 :=
  oddPrime_step 2 7 11 oddPrime_2 (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)
theorem oddPrime_4 : oddPrime 4 = 13 :=
  oddPrime_step 3 11 13 oddPrime_3 (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r; norm_num)
theorem oddPrime_5 : oddPrime 5 = 17 :=
  oddPrime_step 4 13 17 oddPrime_4 (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)
theorem oddPrime_6 : oddPrime 6 = 19 :=
  oddPrime_step 5 17 19 oddPrime_5 (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r; norm_num)
theorem oddPrime_7 : oddPrime 7 = 23 :=
  oddPrime_step 6 19 23 oddPrime_6 (by norm_num) (by norm_num)
    (by intro r h1 h2; interval_cases r <;> norm_num)

theorem oddPrime_eq_op (j : ℕ) (hj : j < 8) : oddPrime j = op j := by
  interval_cases j
  · rfl
  · exact oddPrime_1
  · exact oddPrime_2
  · exact oddPrime_3
  · exact oddPrime_4
  · exact oddPrime_5
  · exact oddPrime_6
  · exact oddPrime_7

theorem op_le_oddPrime (j : ℕ) : op j ≤ oddPrime j := by
  rcases lt_or_ge j 8 with h | h
  · exact (oddPrime_eq_op j h).ge
  · unfold op
    rw [List.getD_eq_default _ _ (by simpa using h)]
    exact three_le_oddPrime j

/-- `∏_j op (i + j) ^ ks[j]`. -/
def pv : ℕ → List ℕ → ℕ
  | _, [] => 1
  | i, k :: ks => op i ^ k * pv (i + 1) ks

/-- The factorization list `[(op i, ks[0]), (op (i+1), ks[1]), …]`. -/
def cfl : ℕ → List ℕ → FL
  | _, [] => []
  | i, k :: ks => (op i, k) :: cfl (i + 1) ks

theorem val_cfl : ∀ (i : ℕ) (ks : List ℕ), (cfl i ks).val = pv i ks
  | _, [] => rfl
  | i, k :: ks => by simp only [cfl, pv, FL.val, val_cfl (i + 1) ks]

/-- Product-bounded DFS: exponent lists `ks` (entries in `[1, 26]`, length `≤ fuel`) with
`acc · ∏_j op (i + j) ^ ks[j] < 10^8`. -/
def gen : ℕ → ℕ → ℕ → List (List ℕ)
  | 0, _, _ => [[]]
  | fuel + 1, i, acc => [] :: (List.range' 1 26).flatMap (fun k =>
      if acc * op i ^ k < 10 ^ 8 then (gen fuel (i + 1) (acc * op i ^ k)).map (k :: ·) else [])

theorem three_pow_le_pv : ∀ (i : ℕ) (ks : List ℕ), (∀ k ∈ ks, 1 ≤ k) → 3 ^ ks.length ≤ pv i ks
  | _, [], _ => by simp [pv]
  | i, k :: ks, h => by
    simp only [pv, List.length_cons, pow_succ]
    have hk : k ≠ 0 := by have := h k (by simp); omega
    have h1 : 3 ≤ op i ^ k := le_trans (three_le_op i) (Nat.le_self_pow hk _)
    have h2 := three_pow_le_pv (i + 1) ks (fun k' hk' => h k' (by simp [hk']))
    calc 3 ^ ks.length * 3 ≤ pv (i + 1) ks * op i ^ k := Nat.mul_le_mul h2 h1
      _ = op i ^ k * pv (i + 1) ks := Nat.mul_comm _ _

theorem mem_gen : ∀ (ks : List ℕ) (fuel i acc : ℕ), ks.length ≤ fuel → (∀ k ∈ ks, 1 ≤ k) →
    1 ≤ acc → acc * pv i ks < 10 ^ 8 → ks ∈ gen fuel i acc
  | [], fuel, i, acc, _, _, _, _ => by cases fuel <;> simp [gen]
  | k :: ks, 0, i, acc, hl, _, _, _ => by simp at hl
  | k :: ks, fuel + 1, i, acc, hl, hk, hacc, hlt => by
    simp only [gen, List.mem_cons, List.mem_flatMap, List.mem_range'_1]
    right
    have hk1 : 1 ≤ k := hk k (by simp)
    have hks : ∀ k' ∈ ks, 1 ≤ k' := fun k' hk' => hk k' (by simp [hk'])
    have hpv : 1 ≤ pv (i + 1) ks :=
      le_trans (Nat.one_le_pow _ _ (by norm_num)) (three_pow_le_pv (i + 1) ks hks)
    have hlt' : acc * op i ^ k * pv (i + 1) ks < 10 ^ 8 := by
      simpa [pv, Nat.mul_assoc] using hlt
    have hA : acc * op i ^ k < 10 ^ 8 := lt_of_le_of_lt (Nat.le_mul_of_pos_right _ hpv) hlt'
    have hk17 : k < 17 := by
      by_contra h
      have e1 : 3 ^ 17 ≤ 3 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      have e2 : 3 ^ k ≤ op i ^ k := Nat.pow_le_pow_left (three_le_op i) k
      have e3 : op i ^ k ≤ acc * op i ^ k := Nat.le_mul_of_pos_left _ hacc
      have e4 : (3 : ℕ) ^ 17 = 129140163 := by norm_num
      omega
    have hpos : 1 ≤ acc * op i ^ k :=
      Nat.mul_pos hacc (Nat.pow_pos (by have := three_le_op i; omega))
    refine ⟨k, ⟨by omega, by omega⟩, ?_⟩
    rw [if_pos hA]
    exact List.mem_map.mpr ⟨ks, mem_gen ks fuel (i + 1) _ (by simpa using hl) hks hpos hlt', rfl⟩

/-- The 26 canonical shapes (exponent lists in increasing odd-prime order) with
`canon < 10^8` on which the `T_ext` certificate fails (`G ≥ 1`).  Reproduced by
`experiments/l4_shapes.py`; `gen 17 0 1` has 779 entries = 778 shapes + `[]`. -/
def shapes26 : List (List ℕ) :=
  [[2, 2, 1, 1, 1, 1, 1], [2, 2, 2, 1, 1, 1], [3, 1, 1, 1, 1, 1, 1], [3, 1, 2, 1, 1, 1],
   [3, 2, 1, 1, 1, 1], [3, 2, 2, 1, 1, 1], [3, 2, 2, 1, 2], [3, 2, 2, 2, 1], [3, 3, 1, 1, 1, 1],
   [3, 3, 2, 1, 1], [4, 1, 1, 1, 1, 1], [4, 1, 1, 1, 2, 1], [4, 1, 1, 2, 1, 1],
   [4, 1, 2, 1, 1, 1], [4, 2, 1, 1, 1, 1], [4, 2, 2, 1, 1], [4, 2, 3, 1, 1], [4, 3, 2, 1, 1],
   [4, 4, 1, 1, 1], [5, 1, 1, 1, 1, 1], [5, 2, 1, 1, 2], [5, 2, 1, 2, 1], [5, 2, 2, 1, 1],
   [5, 3, 1, 1, 1], [6, 1, 1, 1, 1, 1], [6, 3, 1, 1, 1]]

/-- Kernel check over the DFS output (step (4) of the sketch). -/
theorem gen_check : ∀ ks ∈ gen 17 0 1, ks.length ≤ 7 ∧ (cfl 0 ks).Valid ∧
    (certT_FL (cfl 0 ks) = false → ks ∈ shapes26) := by
  decide +kernel

/-- Exponents of `n` in increasing prime order (the order `canon` uses). -/
def shapeOf (n : ℕ) : List ℕ := n.primeFactorsList.dedup.map (n.factorization ·)

theorem pv_le_mapIdx (g : ℕ → ℕ) : ∀ (l : List ℕ) (i : ℕ),
    pv i (l.map g) ≤ (l.mapIdx (fun j p => oddPrime (i + j) ^ g p)).prod
  | [], i => by simp [pv]
  | a :: l, i => by
    have h := pv_le_mapIdx g l (i + 1)
    have e : (fun j p => oddPrime (i + (j + 1)) ^ g p) = (fun j p => oddPrime (i + 1 + j) ^ g p) := by
      funext j p; rw [show i + (j + 1) = i + 1 + j by omega]
    simp only [List.map_cons, List.mapIdx_cons, List.prod_cons, pv, Nat.add_zero]
    rw [e]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (op_le_oddPrime i) _) h

theorem pv_eq_mapIdx (g : ℕ → ℕ) : ∀ (l : List ℕ) (i : ℕ), i + l.length ≤ 8 →
    pv i (l.map g) = (l.mapIdx (fun j p => oddPrime (i + j) ^ g p)).prod
  | [], i, _ => by simp [pv]
  | a :: l, i, hl => by
    simp only [List.length_cons] at hl
    have h := pv_eq_mapIdx g l (i + 1) (by omega)
    have e : (fun j p => oddPrime (i + (j + 1)) ^ g p) = (fun j p => oddPrime (i + 1 + j) ^ g p) := by
      funext j p; rw [show i + (j + 1) = i + 1 + j by omega]
    simp only [List.map_cons, List.mapIdx_cons, List.prod_cons, pv, Nat.add_zero]
    rw [e, h, oddPrime_eq_op i (by omega)]

theorem pv_le_canon (n : ℕ) : pv 0 (shapeOf n) ≤ canon n := by
  have := pv_le_mapIdx (n.factorization ·) n.primeFactorsList.dedup 0
  simpa only [Nat.zero_add, shapeOf, canon] using this

theorem canon_eq_pv (n : ℕ) (h : (shapeOf n).length ≤ 8) : canon n = pv 0 (shapeOf n) := by
  have := pv_eq_mapIdx (n.factorization ·) n.primeFactorsList.dedup 0
    (by simpa [shapeOf] using h)
  simpa only [Nat.zero_add, shapeOf, canon] using this.symm

theorem one_le_of_mem_shapeOf {n k : ℕ} (hn0 : n ≠ 0) (hk : k ∈ shapeOf n) : 1 ≤ k := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hk
  have hmem : p ∈ n.primeFactorsList := List.mem_dedup.mp hp
  exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactorsList hmem) hn0
    (Nat.dvd_of_mem_primeFactorsList hmem)

/-- Shape level of `canonical_shapes_check`. -/
theorem shape_mem (n : ℕ) (hodd : Odd n) (hlt : n < 10 ^ 8) (hcan : 1 ≤ Gn (canon n)) :
    shapeOf n ∈ shapes26 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have hpos : ∀ k ∈ shapeOf n, 1 ≤ k := fun k hk => one_le_of_mem_shapeOf hn0 hk
  have hle : pv 0 (shapeOf n) < 10 ^ 8 :=
    lt_of_le_of_lt (pv_le_canon n) (lt_of_le_of_lt (canon_le_proof n hodd) hlt)
  have hlen : (shapeOf n).length ≤ 17 := by
    have h3 := three_pow_le_pv 0 (shapeOf n) hpos
    by_contra h
    have e1 : 3 ^ 18 ≤ 3 ^ (shapeOf n).length := Nat.pow_le_pow_right (by norm_num) (by omega)
    have e2 : (3 : ℕ) ^ 18 = 387420489 := by norm_num
    omega
  have hmem : shapeOf n ∈ gen 17 0 1 := mem_gen _ 17 0 1 hlen hpos le_rfl (by simpa using hle)
  obtain ⟨hl7, hval, hcert⟩ := gen_check _ hmem
  have hc : canon n = (cfl 0 (shapeOf n)).val := by
    rw [val_cfl, canon_eq_pv n (by omega)]
  apply hcert
  have hcanpos : 0 < canon n := hc ▸ FL.val_pos hval
  have hnot : ¬ certT (canon n) := fun h =>
    absurd ((certT_iff_G _ hcanpos).mp h) (not_lt.mpr hcan)
  rw [hc] at hnot
  cases hb : certT_FL (cfl 0 (shapeOf n)) with
  | false => rfl
  | true => exact absurd ((certT_FL_iff hval).mp hb) hnot


/-! ## Prime-tuple level (no monotonicity needed: unpruned enumeration, 1261 tuples) -/

/-- Candidates `p, p+1, …` while `acc · p^S < 10^8` (at most `fuel`). -/
def cands : ℕ → ℕ → ℕ → ℕ → List ℕ
  | 0, _, _, _ => []
  | fuel + 1, p, acc, S => if acc * p ^ S < 10 ^ 8 then p :: cands fuel (p + 1) acc S else []

theorem mem_cands : ∀ (fuel p acc S q : ℕ), p ≤ q → q < p + fuel → acc * q ^ S < 10 ^ 8 →
    q ∈ cands fuel p acc S
  | 0, p, _, _, q, h1, h2, _ => by omega
  | fuel + 1, p, acc, S, q, h1, h2, h3 => by
    have hp : acc * p ^ S < 10 ^ 8 :=
      lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 S)) h3
    simp only [cands, if_pos hp, List.mem_cons]
    rcases Nat.eq_or_lt_of_le h1 with h | h
    · exact Or.inl h.symm
    · exact Or.inr (mem_cands fuel (p + 1) acc S q h (by omega) h3)

/-- Increasing prime tuples with exponents `ks`, first prime `> prev`, `acc · ∏ < 10^8`. -/
def tup : List ℕ → ℕ → ℕ → List FL
  | [], _, _ => [[]]
  | k :: ks, prev, acc =>
    ((cands (10 ^ 8) (prev + 1) acc (k + ks.sum)).filter (fun p => decide (Nat.Prime p))).flatMap
      (fun p => (tup ks p (acc * p ^ k)).map ((p, k) :: ·))

theorem pow_sum_le_val (p : ℕ) : ∀ (r : FL), (∀ x ∈ r, p ≤ x.1) →
    p ^ (r.map Prod.snd).sum ≤ FL.val r
  | [], _ => by simp [FL.val]
  | (q, j) :: r, h => by
    simp only [List.map_cons, List.sum_cons, FL.val, pow_add]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left (h (q, j) (by simp)) j)
      (pow_sum_le_val p r (fun x hx => h x (by simp [hx])))

theorem mem_tup : ∀ (l : FL) (prev acc : ℕ), (l.map Prod.fst).Pairwise (· < ·) →
    (∀ x ∈ l, x.1.Prime) → (∀ x ∈ l, 1 ≤ x.2) → (∀ x ∈ l, prev < x.1) → 1 ≤ acc →
    acc * FL.val l < 10 ^ 8 →
    l ∈ tup (l.map Prod.snd) prev acc
  | [], _, _, _, _, _, _, _, _ => by simp [tup]
  | (p, k) :: r, prev, acc, hs, hpr, hk, hprev, hacc, hlt => by
    simp only [List.map_cons, List.pairwise_cons, List.mem_map] at hs
    simp only [List.map_cons, tup, List.mem_flatMap, List.mem_filter, List.mem_map,
      decide_eq_true_eq]
    have hrp : ∀ x ∈ r, p < x.1 := fun x hx => hs.1 x.1 ⟨x, hx, rfl⟩
    have hval : FL.val ((p, k) :: r) = p ^ k * FL.val r := rfl
    rw [hval] at hlt
    refine ⟨p, ⟨?_, hpr (p, k) (by simp)⟩, r, ?_, rfl⟩
    · have hS : acc * p ^ (k + (r.map Prod.snd).sum) < 10 ^ 8 := by
        rw [pow_add]
        calc acc * (p ^ k * p ^ (r.map Prod.snd).sum) ≤ acc * (p ^ k * FL.val r) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
                (pow_sum_le_val p r (fun x hx => (hrp x hx).le)))
          _ < 10 ^ 8 := hlt
      have hp1 : prev + 1 ≤ p := hprev (p, k) (by simp)
      have hp2 : p < 10 ^ 8 := by
        have hk1 : 1 ≤ k := hk (p, k) (by simp)
        have e1 : p ≤ p ^ (k + (r.map Prod.snd).sum) := Nat.le_self_pow (by omega) _
        have e2 : p ^ (k + (r.map Prod.snd).sum) ≤ acc * p ^ (k + (r.map Prod.snd).sum) :=
          Nat.le_mul_of_pos_left _ hacc
        omega
      exact mem_cands _ _ _ _ _ hp1 (by omega) hS
    · have hp0 : 0 < p := (hpr (p, k) (by simp)).pos
      exact mem_tup r p (acc * p ^ k) hs.2 (fun x hx => hpr x (by simp [hx]))
        (fun x hx => hk x (by simp [hx])) hrp (Nat.mul_pos hacc (Nat.pow_pos hp0))
        (by rw [Nat.mul_assoc]; exact hlt)

/-- Kernel check over the 1261 prime tuples of the 26 shapes: certificate failure ⟹ `list78`. -/
theorem tuple_check : ∀ ks ∈ shapes26, ∀ f ∈ tup ks 2 1,
    certT_FL f = false → FL.val f ∈ list78 := by
  decide +kernel

theorem val_eq_prod : ∀ f : FL, FL.val f = (f.map (fun x => x.1 ^ x.2)).prod
  | [] => rfl
  | (p, k) :: r => by simp only [FL.val, List.map_cons, List.prod_cons, val_eq_prod r]

/-- The factorization list of `n` in increasing prime order. -/
def nFL (n : ℕ) : FL := n.primeFactorsList.dedup.map (fun p => (p, n.factorization p))

theorem nFL_snd (n : ℕ) : (nFL n).map Prod.snd = shapeOf n := by
  simp only [nFL, shapeOf, List.map_map]; rfl

theorem nFL_fst (n : ℕ) : (nFL n).map Prod.fst = n.primeFactorsList.dedup := by
  simp only [nFL, List.map_map]; exact List.map_id' _

theorem nFL_val (n : ℕ) (hn0 : n ≠ 0) : FL.val (nFL n) = n := by
  rw [val_eq_prod, nFL, List.map_map]
  have hpf : n.primeFactors = n.primeFactorsList.dedup.toFinset := by
    ext r; simp [List.mem_dedup]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
  rw [Finsupp.prod, Nat.support_factorization, hpf, List.prod_toFinset _ (List.nodup_dedup _)]
  rfl

theorem nFL_mem {n : ℕ} {x : ℕ × ℕ} (hx : x ∈ nFL n) :
    x.1 ∈ n.primeFactorsList ∧ x.2 = n.factorization x.1 := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
  exact ⟨List.mem_dedup.mp hp, rfl⟩

/-- Prime-tuple level: the `canonical_shapes_check` leaf (statement as in `Skeleton.lean`). -/
theorem canonical_shapes_check_proof (n : ℕ) (hodd : Odd n) (hlt : n < 10 ^ 8)
    (hcan : 1 ≤ Gn (canon n)) (hG : 1 ≤ Gn n) : n ∈ list78 := by
  have hn0 : n ≠ 0 := by rintro rfl; exact absurd hodd (by decide)
  have hsh := shape_mem n hodd hlt hcan
  have hnd : n.primeFactorsList.dedup.Nodup := List.nodup_dedup _
  have hlt' : n.primeFactorsList.dedup.Pairwise (· < ·) :=
    (((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _)).and hnd).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hpr : ∀ x ∈ nFL n, x.1.Prime := fun x hx =>
    Nat.prime_of_mem_primeFactorsList (nFL_mem hx).1
  have hk : ∀ x ∈ nFL n, 1 ≤ x.2 := fun x hx => by
    rw [(nFL_mem hx).2]
    have hm := (nFL_mem hx).1
    exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactorsList hm) hn0
      (Nat.dvd_of_mem_primeFactorsList hm)
  have h2 : ∀ x ∈ nFL n, 2 < x.1 := fun x hx => by
    have hm := (nFL_mem hx).1
    have hp := Nat.prime_of_mem_primeFactorsList hm
    have hne : x.1 ≠ 2 := by
      intro h
      have h2 : 2 ∣ n := h ▸ Nat.dvd_of_mem_primeFactorsList hm
      exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr h2)
    have := hp.two_le
    omega
  have hmem : nFL n ∈ tup (shapeOf n) 2 1 := by
    have := mem_tup (nFL n) 2 1 (by rw [nFL_fst]; exact hlt') hpr hk h2 le_rfl
      (by rw [Nat.one_mul, nFL_val n hn0]; exact hlt)
    rwa [nFL_snd] at this
  have hval : (nFL n).Valid := ⟨fun x hx => ⟨hpr x hx, hk x hx⟩, by rw [nFL_fst]; exact hnd⟩
  have hnot : ¬ certT n := fun h =>
    absurd ((certT_iff_G _ (Nat.pos_of_ne_zero hn0)).mp h) (not_lt.mpr hG)
  have hcert : certT_FL (nFL n) = false := by
    cases hb : certT_FL (nFL n) with
    | false => rfl
    | true => exact absurd (nFL_val n hn0 ▸ (certT_FL_iff hval).mp hb) hnot
  have := tuple_check _ hsh _ hmem hcert
  rwa [nFL_val n hn0] at this

end Shapes
end Erdos7
