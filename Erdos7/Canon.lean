import Erdos7.Defs
import Erdos7.Algebra
import Erdos7.Shape

/-!
# Erdős #7: canonical shape reduction, `G(n) ≤ G(canon n)` and `canon n ≤ n`

Source: `experiments/l3_proof_sketch.md` §3c (vii).

## Paper sketch of `G_le_G_canon`
Let `ps = n.primeFactorsList.dedup` (strictly increasing list of the prime factors), `ω = |ps|`.
(1) `oddPrime` is a strictly increasing sequence of odd primes, and every prime
    `r > oddPrime i` satisfies `r ≥ oddPrime (i+1)` (`oddPrime_prime`, `oddPrime_lt_succ`,
    `oddPrime_succ_le`).
(2) For a strictly increasing list of odd primes `l`, `oddPrime i ≤ l[i]` (`oddPrime_le_get`).
(3) `canon n = ∏_i oddPrime i ^ k_i` has prime factors `{oddPrime i | i < ω}` and exponent
    `k_i = v_{ps[i]}(n)` at `oddPrime i`.
(4) Reindex both `G`s over `range ω`; termwise `xK ps[i] k_i ≤ xK (oddPrime i) k_i`
    (`xK_le_oddPrime`, from `xK_anti_p`), and `Gx_mono`.
(3) is `canon_eq`, `factorization_canon`, `primeFactors_canon`; (4) is `Gx_image` +
`G_le_G_canon_proof`.  `canon_le_proof`: `∏ oddPrime i ^ k_i ≤ ∏ ps[i] ^ k_i = n`.
-/

namespace Erdos7

/-- `oddPrime (i+1)` is the least prime `≥ oddPrime i + 1`. -/
theorem oddPrime_succ (i : ℕ) :
    oddPrime (i + 1) = Nat.find (Nat.exists_infinite_primes (oddPrime i + 1)) := by
  rw [oddPrime]

theorem oddPrime_prime : ∀ i, (oddPrime i).Prime
  | 0 => by rw [oddPrime]; exact Nat.prime_three
  | i + 1 => by
    rw [oddPrime_succ]
    exact (Nat.find_spec (Nat.exists_infinite_primes (oddPrime i + 1))).2

theorem oddPrime_lt_succ (i : ℕ) : oddPrime i < oddPrime (i + 1) := by
  rw [oddPrime_succ]
  exact (Nat.find_spec (Nat.exists_infinite_primes (oddPrime i + 1))).1

/-- Minimality: a prime `r > oddPrime i` is `≥ oddPrime (i+1)`. -/
theorem oddPrime_succ_le (i r : ℕ) (hr : r.Prime) (hlt : oddPrime i < r) :
    oddPrime (i + 1) ≤ r := by
  rw [oddPrime_succ]
  exact Nat.find_min' _ ⟨hlt, hr⟩

theorem oddPrime_strictMono : StrictMono oddPrime := strictMono_nat_of_lt_succ oddPrime_lt_succ

theorem three_le_oddPrime (i : ℕ) : 3 ≤ oddPrime i := by
  have h0 : oddPrime 0 = 3 := by rw [oddPrime]
  have := oddPrime_strictMono.monotone (Nat.zero_le i)
  omega

theorem oddPrime_ne_two (i : ℕ) : oddPrime i ≠ 2 := by
  have := three_le_oddPrime i
  omega

/-- Termwise step of (4): for a prime `p ≥ oddPrime i`, `x_p(k) ≤ x_{oddPrime i}(k)`. -/
theorem xK_le_oddPrime (i p k : ℕ) (hp : p.Prime) (hle : oddPrime i ≤ p) :
    xK p k ≤ xK (oddPrime i) k := by
  rcases Nat.eq_or_lt_of_le hle with h | h
  · rw [h]
  · rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp [xK]
    · exact (xK_anti_p (oddPrime i) p k (oddPrime_prime i) hp (oddPrime_ne_two i) h hk).le

/-- (2) For a strictly increasing list of odd primes, `oddPrime i ≤ l[i]`. -/
theorem oddPrime_le_getElem (l : List ℕ) (hl : l.Pairwise (· < ·))
    (hpr : ∀ r ∈ l, r.Prime ∧ r ≠ 2) : ∀ (i : ℕ) (hi : i < l.length), oddPrime i ≤ l[i] := by
  intro i
  induction i with
  | zero =>
    intro hi
    have h := hpr l[0] (List.getElem_mem hi)
    have h2 := h.1.two_le
    have h0 : oddPrime 0 = 3 := by rw [oddPrime]
    rw [h0]
    rcases h.1.eq_two_or_odd with h' | h'
    · exact absurd h' h.2
    · omega
  | succ i ih =>
    intro hi
    have hlt : l[i] < l[i + 1] :=
      List.pairwise_iff_getElem.mp hl i (i + 1) (by omega) hi (by omega)
    exact oddPrime_succ_le i _ (hpr _ (List.getElem_mem hi)).1
      (lt_of_le_of_lt (ih (by omega)) hlt)

/-- (3a) `canon n` as a product over `Fin ω`. -/
theorem canon_eq (n : ℕ) : canon n = ∏ i : Fin n.primeFactorsList.dedup.length,
    oddPrime i ^ n.factorization (n.primeFactorsList.dedup.get i) := by
  unfold canon
  rw [List.mapIdx_eq_ofFn, List.prod_ofFn]

/-- (3b) The exponent of `oddPrime i` in `canon n` is `v_{ps[i]}(n)`. -/
theorem factorization_canon (n : ℕ) (i : Fin n.primeFactorsList.dedup.length) :
    (canon n).factorization (oddPrime i) = n.factorization (n.primeFactorsList.dedup.get i) := by
  rw [canon_eq, Nat.factorization_prod
    (fun (j : Fin n.primeFactorsList.dedup.length) _ => pow_ne_zero _ (oddPrime_prime (j : ℕ)).ne_zero),
    Finset.sum_apply']
  rw [Finset.sum_eq_single i]
  · rw [(oddPrime_prime i).factorization_pow, Finsupp.single_eq_same]
  · intro j _ hji
    rw [(oddPrime_prime j).factorization_pow, Finsupp.single_eq_of_ne]
    intro h
    exact hji (Fin.ext (oddPrime_strictMono.injective h.symm))
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- (3c) The prime factors of `canon n` are `oddPrime 0, …, oddPrime (ω - 1)`. -/
theorem primeFactors_canon (n : ℕ) :
    (canon n).primeFactors =
      Finset.univ.image (fun i : Fin n.primeFactorsList.dedup.length => oddPrime i) := by
  ext r
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, Finset.mem_image]
  constructor
  · intro hr
    by_contra hne
    simp only [not_exists, not_and] at hne
    apply hr
    rw [canon_eq, Nat.factorization_prod
      (fun (j : Fin n.primeFactorsList.dedup.length) _ =>
        pow_ne_zero _ (oddPrime_prime (j : ℕ)).ne_zero),
      Finset.sum_apply']
    apply Finset.sum_eq_zero
    intro j _
    rw [(oddPrime_prime j).factorization_pow, Finsupp.single_apply,
      if_neg (hne j (Finset.mem_univ j))]
  · rintro ⟨i, _, rfl⟩
    rw [factorization_canon]
    have hmem : n.primeFactorsList.dedup.get i ∈ n.primeFactorsList :=
      List.mem_dedup.mp (List.get_mem _ _)
    have hn0 : n ≠ 0 := by
      rintro rfl
      have hi := i.2
      simp at hi
    exact (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactorsList hmem) hn0
      (Nat.dvd_of_mem_primeFactorsList hmem)).ne'

/-- `Gx` is invariant under an injective relabelling. -/
theorem Gx_image (S : Finset ℕ) (e : ℕ → ℕ) (he : Set.InjOn e S) (x : ℕ → ℚ) :
    Gx (S.image e) x = Gx S (fun i => x (e i)) := by
  unfold Gx
  rw [Finset.prod_image he, Finset.sum_image he]

/-- For odd `n`: `G(n) ≤ G(canon n)`. -/
theorem G_le_G_canon_proof (n : ℕ) (hn : Odd n) : Gn n ≤ Gn (canon n) := by
  classical
  have hnd : n.primeFactorsList.dedup.Nodup := List.nodup_dedup _
  have hlt : n.primeFactorsList.dedup.Pairwise (· < ·) :=
    (((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _)).and hnd).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hmem : ∀ r ∈ n.primeFactorsList.dedup, r.Prime ∧ r ≠ 2 := by
    intro r hr
    have hr' : r ∈ n.primeFactorsList := List.mem_dedup.mp hr
    refine ⟨Nat.prime_of_mem_primeFactorsList hr', ?_⟩
    rintro rfl
    have h2 : 2 ∣ n := Nat.dvd_of_mem_primeFactorsList hr'
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h2)
  have hPn : n.primeFactors = (Finset.range n.primeFactorsList.dedup.length).image
      (fun i => n.primeFactorsList.dedup.getD i 0) := by
    ext r
    rw [Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, Finset.mem_image,
      List.mem_iff_getElem]
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨i, Finset.mem_range.mpr hi, List.getD_eq_getElem _ _ hi⟩
    · rintro ⟨i, hi, rfl⟩
      have hi' := Finset.mem_range.mp hi
      exact ⟨i, hi', (List.getD_eq_getElem _ _ hi').symm⟩
  have hPc : (canon n).primeFactors = (Finset.range n.primeFactorsList.dedup.length).image
      oddPrime := by
    rw [primeFactors_canon]
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, hi⟩, rfl⟩
  have hinjn : Set.InjOn (fun i => n.primeFactorsList.dedup.getD i 0)
      (Finset.range n.primeFactorsList.dedup.length : Set ℕ) := by
    intro i hi j hj hij
    have hi' : i < n.primeFactorsList.dedup.length := Finset.mem_range.mp hi
    have hj' : j < n.primeFactorsList.dedup.length := Finset.mem_range.mp hj
    simp only [List.getD_eq_getElem _ _ hi', List.getD_eq_getElem _ _ hj'] at hij
    exact (List.Nodup.getElem_inj_iff hnd).mp hij
  have hinjc : Set.InjOn oddPrime (Finset.range n.primeFactorsList.dedup.length : Set ℕ) :=
    oddPrime_strictMono.injective.injOn
  unfold Gn
  rw [hPn, hPc, Gx_image _ _ hinjn, Gx_image _ _ hinjc]
  apply Gx_mono
  · intro i _
    unfold xK
    positivity
  · intro i hi
    have hi' : i < n.primeFactorsList.dedup.length := Finset.mem_range.mp hi
    have hfc := factorization_canon n ⟨i, hi'⟩
    simp only [List.get_eq_getElem] at hfc
    simp only [hfc, List.getD_eq_getElem _ _ hi']
    exact xK_le_oddPrime i _ _ (hmem _ (List.getElem_mem hi')).1
      (oddPrime_le_getElem _ hlt hmem i hi')

/-- For odd `n`: `canon n ≤ n` (`oddPrime i ≤ ps[i]` termwise). -/
theorem canon_le_proof (n : ℕ) (hn : Odd n) : canon n ≤ n := by
  classical
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hn) ⟨0, rfl⟩
  have hnd : n.primeFactorsList.dedup.Nodup := List.nodup_dedup _
  have hlt : n.primeFactorsList.dedup.Pairwise (· < ·) :=
    (((Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _)).and hnd).imp
      (fun h => lt_of_le_of_ne h.1 h.2)
  have hmem : ∀ r ∈ n.primeFactorsList.dedup, r.Prime ∧ r ≠ 2 := by
    intro r hr
    have hr' : r ∈ n.primeFactorsList := List.mem_dedup.mp hr
    refine ⟨Nat.prime_of_mem_primeFactorsList hr', ?_⟩
    rintro rfl
    have h2 : 2 ∣ n := Nat.dvd_of_mem_primeFactorsList hr'
    exact (Nat.not_even_iff_odd.mpr hn) (even_iff_two_dvd.mpr h2)
  have himg : Finset.univ.image (fun i : Fin n.primeFactorsList.dedup.length =>
      n.primeFactorsList.dedup.get i) = n.primeFactors := by
    ext r
    rw [Finset.mem_image, Nat.primeFactors, List.mem_toFinset, ← List.mem_dedup, List.mem_iff_get]
    simp only [Finset.mem_univ, true_and]
  have hinj : Set.InjOn (fun i : Fin n.primeFactorsList.dedup.length =>
      n.primeFactorsList.dedup.get i)
      (↑(Finset.univ : Finset (Fin n.primeFactorsList.dedup.length))) :=
    fun i _ j _ h => (List.Nodup.get_inj_iff hnd).mp h
  calc canon n = ∏ i : Fin n.primeFactorsList.dedup.length,
        oddPrime i ^ n.factorization (n.primeFactorsList.dedup.get i) := canon_eq n
    _ ≤ ∏ i : Fin n.primeFactorsList.dedup.length,
        (n.primeFactorsList.dedup.get i) ^ n.factorization (n.primeFactorsList.dedup.get i) := by
      apply Finset.prod_le_prod'
      intro i _
      apply Nat.pow_le_pow_left
      have := oddPrime_le_getElem _ hlt hmem i i.2
      simpa [List.get_eq_getElem] using this
    _ = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
      rw [← himg, Finset.prod_image hinj]
    _ = n := by
      conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
      rw [Finsupp.prod, Nat.support_factorization]


#print axioms oddPrime_le_getElem
#print axioms factorization_canon
#print axioms primeFactors_canon
#print axioms G_le_G_canon_proof
#print axioms canon_le_proof
#print axioms xK_le_oddPrime

end Erdos7
