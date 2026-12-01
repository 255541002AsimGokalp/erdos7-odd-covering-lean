import Erdos7.Defs
import Erdos7.Algebra

/-!
# Erdős #7: CRT infrastructure for `union_le_Fs`

Oturum L3 (parça): proven building blocks for the union bound `union_le_Fs` (Skeleton (ii)).
Source: `experiments/l3_proof_sketch.md` §3 (Lemma 1, Lemma 3), §3b, §3c.

Paper sketch (notation `k_p = Q.factorization p`, `P = Q.primeFactors`):
* (L1) `Q = ∏_{p ∈ P} p^{k_p}` with pairwise coprime factors, so `y ↦ (y mod p^{k_p})_p` is
  injective on `[0, Q)` (all components agree ⟹ `Q ∣ y' - y`).
* (L2) Counting: the map is injective from `[0, Q)` into `∏_p [0, p^{k_p})`, and both sides have
  `Q` elements, hence it is a bijection; restricting to `∏_p A_p` gives
  `#{y < Q : ∀ p, y mod p^{k_p} ∈ A_p} = ∏_p #A_p`.
* (L3) A class `c mod p^e` with `e ≤ k_p` depends only on `y mod p^{k_p}`; hence the set of
  `y < Q` missed by every tower is the CRT product of the `S_p`, of size `∏_p s_p`.
* (L4) For `d ∣ Q`: `y ≡ c (mod d)` implies `y mod p^{k_p} ≡ c (mod p^{e_p})` for `p ∣ d`
  (`e_p = v_p(d) ≤ k_p`).  So the points of the class `d` whose `p`-components lie in `S_p` for
  `p ∤ d` sit in the CRT box `∏_{p ∣ d} {z < p^{k_p} : z ≡ c (p^{e_p})} × ∏_{p ∤ d} S_p`, of size
  `≤ ∏_{p ∣ d} p^{k_p - e_p} · ∏_{p ∤ d} s_p` (`card_class_le`, L2).
* (L5) A covered `y < Q` either misses `T` (tower-uncovered set, `Q - ∏ s_p` such `y`), or lies in
  `T` and in a class `d` with `ω(d) ≥ 2` (a class with `ω(d) = 1` is a tower class `p^e`, which
  `T` avoids); union bound + L3 + L4 give `union_le_Fs_proof`, the statement of
  `Skeleton.union_le_Fs` verbatim.
-/

namespace Erdos7

open Finset

/-- `Q = ∏_{p ∣ Q} p^{k_p}`. -/
theorem prod_pow_factorization_eq (Q : ℕ) (hQ : 0 < Q) :
    ∏ p ∈ Q.primeFactors, p ^ Q.factorization p = Q := by
  have := Nat.prod_factorization_pow_eq_self hQ.ne'
  rw [Finsupp.prod, Nat.support_factorization] at this
  exact this

/-- (L1) CRT injectivity on `[0, Q)`. -/
theorem crt_inj (Q : ℕ) (hQ : 0 < Q) {y y' : ℕ} (hy : y < Q) (hy' : y' < Q)
    (h : ∀ p ∈ Q.primeFactors, y % p ^ Q.factorization p = y' % p ^ Q.factorization p) :
    y = y' := by
  have hdvd : ((Q : ℕ) : ℤ) ∣ (y' : ℤ) - y := by
    rw [← prod_pow_factorization_eq Q hQ]
    push_cast
    apply Finset.prod_dvd_of_coprime
    · intro p hp q hq hpq
      simp only [Function.onFun]
      rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
        (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
    · intro p hp
      rw [← Nat.cast_pow]
      exact Int.ModEq.dvd (Int.natCast_modEq_iff.mpr (h p hp))
  have h2 : y % Q = y' % Q := Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd)
  rwa [Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hy'] at h2

/-- (L3, pointwise) A class mod `p^e`, `e ≤ k`, only sees `y mod p^k`. -/
theorem modEq_mod_pow_iff (y p k e : ℕ) (he : e ≤ k) (c : ℤ) :
    ((y % p ^ k : ℕ) : ℤ) ≡ c [ZMOD ((p ^ e : ℕ) : ℤ)] ↔ (y : ℤ) ≡ c [ZMOD ((p ^ e : ℕ) : ℤ)] := by
  have h : ((y % p ^ k : ℕ) : ℤ) ≡ (y : ℤ) [ZMOD ((p ^ e : ℕ) : ℤ)] :=
    Int.natCast_modEq_iff.mpr (Nat.mod_mod_of_dvd y (pow_dvd_pow p he))
  exact ⟨fun h' => h.symm.trans h', fun h' => h.trans h'⟩

/-- (L2) CRT product counting: `#{y < Q : ∀ p ∣ Q, y mod p^{k_p} ∈ A_p} = ∏_p #A_p`. -/
theorem card_filter_crt (Q : ℕ) (hQ : 0 < Q) (A : ℕ → Finset ℕ)
    (hA : ∀ p ∈ Q.primeFactors, A p ⊆ range (p ^ Q.factorization p)) :
    ((range Q).filter (fun y => ∀ p ∈ Q.primeFactors, y % p ^ Q.factorization p ∈ A p)).card
      = ∏ p ∈ Q.primeFactors, (A p).card := by
  classical
  -- the CRT map into the full box is surjective (injective + equal cards)
  have hsurj : ∀ f ∈ Q.primeFactors.pi (fun p => range (p ^ Q.factorization p)),
      ∃ y, ∃ _ : y ∈ range Q,
        f = (fun p (_ : p ∈ Q.primeFactors) => y % p ^ Q.factorization p) := by
    apply Finset.surj_on_of_inj_on_of_card_le
      (fun y (_ : y ∈ range Q) => (fun p (_ : p ∈ Q.primeFactors) => y % p ^ Q.factorization p))
    · intro y _
      rw [Finset.mem_pi]
      intro p hp
      exact mem_range.mpr (Nat.mod_lt _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _))
    · intro y y' hy hy' heq
      apply crt_inj Q hQ (mem_range.mp hy) (mem_range.mp hy')
      intro p hp
      exact congrFun (congrFun heq p) hp
    · rw [Finset.card_pi]
      simp only [card_range]
      rw [prod_pow_factorization_eq Q hQ]
  rw [← Finset.card_pi]
  apply Finset.card_bij
    (fun y _ => (fun p (_ : p ∈ Q.primeFactors) => y % p ^ Q.factorization p))
  · intro y hy
    rw [mem_filter] at hy
    rw [Finset.mem_pi]
    exact hy.2
  · intro y hy y' hy' heq
    rw [mem_filter] at hy hy'
    apply crt_inj Q hQ (mem_range.mp hy.1) (mem_range.mp hy'.1)
    intro p hp
    exact congrFun (congrFun heq p) hp
  · intro f hf
    have hf' : f ∈ Q.primeFactors.pi (fun p => range (p ^ Q.factorization p)) := by
      rw [Finset.mem_pi] at hf ⊢
      intro p hp
      exact hA p hp (hf p hp)
    obtain ⟨y, hy, rfl⟩ := hsurj f hf'
    refine ⟨y, ?_, rfl⟩
    rw [mem_filter]
    refine ⟨hy, ?_⟩
    rw [Finset.mem_pi] at hf
    exact hf

/-- (L3) The points of `[0, Q)` missed by every prime-power class `a(p^e) mod p^e`
(`1 ≤ e ≤ k_p`) form the CRT product of the `S_p`; there are `∏_p s_p` of them. -/
theorem card_tower_uncovered (Q : ℕ) (hQ : 0 < Q) (a : ℕ → ℤ) :
    ((range Q).filter (fun y : ℕ => ∀ p ∈ Q.primeFactors, ∀ e ∈ Icc 1 (Q.factorization p),
        ¬ (y : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)])).card
      = ∏ p ∈ Q.primeFactors, towerRest Q p a := by
  have h := card_filter_crt Q hQ (fun p => (range (p ^ Q.factorization p)).filter (fun z : ℕ =>
    ∀ e ∈ Icc 1 (Q.factorization p), ¬ (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)]))
    (fun p _ => filter_subset _ _)
  unfold towerRest
  refine Eq.trans ?_ h
  congr 1
  apply filter_congr
  intro y _
  apply forall₂_congr
  intro p hp
  simp only [mem_filter, mem_range]
  constructor
  · intro H
    refine ⟨Nat.mod_lt _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _), ?_⟩
    intro e he
    rw [modEq_mod_pow_iff y p _ e (mem_Icc.mp he).2]
    exact H e he
  · intro H e he
    rw [← modEq_mod_pow_iff y p _ e (mem_Icc.mp he).2]
    exact H.2 e he

/-- `S_p`: residues of `[0, p^{k_p})` not covered by the `p`-tower (so `#S_p = towerRest`). -/
def towerSet (Q p : ℕ) (a : ℕ → ℤ) : Finset ℕ :=
  (Finset.range (p ^ Q.factorization p)).filter (fun z : ℕ =>
    ∀ e ∈ Finset.Icc 1 (Q.factorization p),
      ¬ (z : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)])

theorem card_towerSet (Q p : ℕ) (a : ℕ → ℤ) : (towerSet Q p a).card = towerRest Q p a := rfl

/-- (L4) A class `c mod d`, `d ∣ Q`, meets the set `{y : y mod p^{k_p} ∈ S_p for p ∤ d}` in at most
`∏_{p ∣ d} p^{k_p - e_p} · ∏_{p ∣ Q, p ∤ d} s_p` points of `[0, Q)`. -/
theorem card_class_on_S_le (Q : ℕ) (hQ : 0 < Q) (a : ℕ → ℤ) (d : ℕ) (hd : d ∣ Q) (c : ℤ) :
    ((range Q).filter (fun y : ℕ => (y : ℤ) ≡ c [ZMOD (d : ℤ)] ∧
        ∀ p ∈ Q.primeFactors, ¬ p ∣ d → y % p ^ Q.factorization p ∈ towerSet Q p a)).card
      ≤ (∏ p ∈ d.primeFactors, p ^ (Q.factorization p - d.factorization p)) *
          ∏ p ∈ Q.primeFactors.filter (fun p => ¬ p ∣ d), towerRest Q p a := by
  classical
  have hd0 : d ≠ 0 := by rintro rfl; exact hQ.ne' (Nat.eq_zero_of_zero_dvd hd)
  set B : ℕ → Finset ℕ := fun p => if p ∣ d then
      (range (p ^ Q.factorization p)).filter
        (fun z : ℕ => (z : ℤ) ≡ c [ZMOD ((p ^ d.factorization p : ℕ) : ℤ)])
    else towerSet Q p a with hB
  have hsub : ((range Q).filter (fun y : ℕ => (y : ℤ) ≡ c [ZMOD (d : ℤ)] ∧
        ∀ p ∈ Q.primeFactors, ¬ p ∣ d → y % p ^ Q.factorization p ∈ towerSet Q p a)) ⊆
      (range Q).filter (fun y => ∀ p ∈ Q.primeFactors, y % p ^ Q.factorization p ∈ B p) := by
    intro y hy
    rw [mem_filter] at hy ⊢
    refine ⟨hy.1, ?_⟩
    intro p hp
    by_cases hpd : p ∣ d
    · simp only [hB, if_pos hpd, mem_filter, mem_range]
      refine ⟨Nat.mod_lt _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _), ?_⟩
      have hle : d.factorization p ≤ Q.factorization p :=
        (Nat.factorization_le_iff_dvd hd0 hQ.ne').mpr hd p
      rw [modEq_mod_pow_iff y p _ _ hle]
      exact Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (Nat.ordProj_dvd d p)) hy.2.1
    · simp only [hB, if_neg hpd]
      exact hy.2.2 p hp hpd
  have hBsub : ∀ p ∈ Q.primeFactors, B p ⊆ range (p ^ Q.factorization p) := by
    intro p _
    simp only [hB]
    split_ifs
    · exact filter_subset _ _
    · exact filter_subset _ _
  have hPd : Q.primeFactors.filter (fun p => p ∣ d) = d.primeFactors := by
    ext p
    simp only [mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨hp, _, _⟩, hpd⟩; exact ⟨hp, hpd, hd0⟩
    · rintro ⟨hp, hpd, _⟩; exact ⟨⟨hp, dvd_trans hpd hd, hQ.ne'⟩, hpd⟩
  calc _ ≤ _ := card_le_card hsub
    _ = ∏ p ∈ Q.primeFactors, (B p).card := card_filter_crt Q hQ B hBsub
    _ = (∏ p ∈ Q.primeFactors.filter (fun p => p ∣ d), (B p).card) *
          ∏ p ∈ Q.primeFactors.filter (fun p => ¬ p ∣ d), (B p).card :=
        (prod_filter_mul_prod_filter_not _ _ _).symm
    _ ≤ _ := by
      apply Nat.mul_le_mul
      · rw [hPd]
        apply prod_le_prod (fun _ _ => Nat.zero_le _)
        intro p hp
        have hpd : p ∣ d := Nat.dvd_of_mem_primeFactors hp
        simp only [hB, if_pos hpd]
        exact card_class_le p _ _ (Nat.prime_of_mem_primeFactors hp).pos
          ((Nat.factorization_le_iff_dvd hd0 hQ.ne').mpr hd p) c
      · apply le_of_eq
        apply prod_congr rfl
        intro p hp
        have hpd : ¬ p ∣ d := (mem_filter.mp hp).2
        exact congrArg card (if_neg hpd)

/-- `ω(d) ≤ 1` and `1 < d ∣ Q` ⟹ `d = p^e` with `p ∣ Q`, `1 ≤ e ≤ k_p`. -/
theorem eq_prime_pow_of_card_le_one (Q : ℕ) (hQ : 0 < Q) {d : ℕ} (hd : d ∈ D Q)
    (h1 : d.primeFactors.card ≤ 1) :
    ∃ p ∈ Q.primeFactors, ∃ e ∈ Icc 1 (Q.factorization p), d = p ^ e := by
  have hdQ : d ∣ Q := (Nat.mem_divisors.mp (mem_filter.mp hd).1).1
  have hd1 : 1 < d := (mem_filter.mp hd).2
  have hd0 : d ≠ 0 := by omega
  obtain ⟨p, hp⟩ : ∃ p, d.primeFactors = {p} := by
    apply Finset.card_eq_one.mp
    have := (Nat.nonempty_primeFactors.mpr hd1).card_pos
    omega
  have hpd : p ∈ d.primeFactors := by rw [hp]; exact mem_singleton_self p
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpd
  have hpdvd : p ∣ d := Nat.dvd_of_mem_primeFactors hpd
  have hdeq : d = p ^ d.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd hd0
    intro q hq hqd
    have : q ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hq, hqd, hd0⟩
    rw [hp] at this
    exact mem_singleton.mp this
  refine ⟨p, Nat.mem_primeFactors.mpr ⟨hpp, dvd_trans hpdvd hdQ, hQ.ne'⟩,
    d.primeFactorsList.length, ?_, hdeq⟩
  rw [mem_Icc]
  constructor
  · exact Nat.pos_of_ne_zero (fun h0 => by rw [h0, pow_zero] at hdeq; omega)
  · have hpow : p ^ d.primeFactorsList.length ∣ Q := by rw [← hdeq]; exact hdQ
    exact (hpp.pow_dvd_iff_le_factorization hQ.ne').mp hpow

/-- (L5) `union_le_Fs` (Skeleton (ii)), proved: towers cover `Q - ∏ s_p` points; every other
covered point lies in the CRT product set `S` and in a class `d` with `ω(d) ≥ 2` (L4). -/
theorem union_le_Fs_proof (Q : ℕ) (hQ : 0 < Q) (a : ℕ → ℤ) :
    (((Finset.range Q).filter (fun y : ℕ => ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)])).card : ℤ)
      ≤ Fs Q (fun p => towerRest Q p a) := by
  classical
  set T := (range Q).filter (fun y : ℕ => ∀ p ∈ Q.primeFactors, ∀ e ∈ Icc 1 (Q.factorization p),
        ¬ (y : ℤ) ≡ a (p ^ e) [ZMOD ((p ^ e : ℕ) : ℤ)]) with hT
  set C : ℕ → Finset ℕ := fun d => (range Q).filter (fun y : ℕ => (y : ℤ) ≡ a d [ZMOD (d : ℤ)] ∧
        ∀ p ∈ Q.primeFactors, ¬ p ∣ d → y % p ^ Q.factorization p ∈ towerSet Q p a) with hC
  have hsub : (range Q).filter (fun y : ℕ => ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)]) ⊆
      (range Q \ T) ∪ ((D Q).filter (fun d => 2 ≤ d.primeFactors.card)).biUnion C := by
    intro y hy
    rw [mem_filter] at hy
    obtain ⟨hyQ, d, hd, hyd⟩ := hy
    by_cases hyT : y ∈ T
    · apply mem_union_right
      rw [mem_biUnion]
      have hT' := (mem_filter.mp hyT).2
      by_cases hω : 2 ≤ d.primeFactors.card
      · refine ⟨d, mem_filter.mpr ⟨hd, hω⟩, ?_⟩
        refine mem_filter.mpr ⟨hyQ, hyd, ?_⟩
        intro p hp _
        unfold towerSet
        rw [mem_filter, mem_range]
        refine ⟨Nat.mod_lt _ (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _), ?_⟩
        intro e he
        rw [modEq_mod_pow_iff y p _ e (mem_Icc.mp he).2]
        exact hT' p hp e he
      · exfalso
        obtain ⟨p, hp, e, he, rfl⟩ := eq_prime_pow_of_card_le_one Q hQ hd (by omega)
        exact hT' p hp e he hyd
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hyQ, hyT⟩)
  have hTcard : T.card = ∏ p ∈ Q.primeFactors, towerRest Q p a := card_tower_uncovered Q hQ a
  have hTsub : T ⊆ range Q := filter_subset _ _
  have hTle : ∏ p ∈ Q.primeFactors, towerRest Q p a ≤ Q := by
    rw [← hTcard]; exact (card_le_card hTsub).trans (card_range Q).le
  have hle : (((range Q).filter (fun y : ℕ => ∃ d ∈ D Q, (y : ℤ) ≡ a d [ZMOD (d : ℤ)])).card)
      ≤ (Q - ∏ p ∈ Q.primeFactors, towerRest Q p a) +
        ∑ d ∈ (D Q).filter (fun d => 2 ≤ d.primeFactors.card),
          (∏ p ∈ d.primeFactors, p ^ (Q.factorization p - d.factorization p)) *
            ∏ p ∈ Q.primeFactors.filter (fun p => ¬ p ∣ d), towerRest Q p a := by
    calc _ ≤ _ := card_le_card hsub
      _ ≤ (range Q \ T).card +
            (((D Q).filter (fun d => 2 ≤ d.primeFactors.card)).biUnion C).card :=
          card_union_le _ _
      _ ≤ (range Q \ T).card +
            ∑ d ∈ (D Q).filter (fun d => 2 ≤ d.primeFactors.card), (C d).card :=
          Nat.add_le_add_left card_biUnion_le _
      _ ≤ _ := by
          rw [card_sdiff_of_subset hTsub, card_range, hTcard]
          apply Nat.add_le_add_left
          apply sum_le_sum
          intro d hd
          have hdQ : d ∣ Q := (Nat.mem_divisors.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
          exact card_class_on_S_le Q hQ a d hdQ (a d)
  have key := (Nat.cast_le (α := ℤ)).mpr hle
  rw [Nat.cast_add, Nat.cast_sub hTle] at key
  unfold Fs
  push_cast at key ⊢
  linarith

end Erdos7
