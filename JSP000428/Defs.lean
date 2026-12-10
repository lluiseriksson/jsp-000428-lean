import Mathlib

open Finset

namespace JSP000428

/-! ### Canonical problem statement definitions (matching FormalConjectures / Erdős #534) -/

/-- A subset `A ⊆ {1, ..., N}` is admissible if `N ∈ A` and every two distinct
elements of `A` have `gcd > 1`. -/
def IsAdmissible (N : ℕ) (A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 N ∧ N ∈ A ∧ (A : Set ℕ).Pairwise fun a b ↦ 1 < Nat.gcd a b

/-- The maximum cardinality of an admissible subset of `{1, ..., N}`. -/
noncomputable def maxCard (N : ℕ) : ℕ :=
  sSup {n | ∃ A : Finset ℕ, IsAdmissible N A ∧ A.card = n}

/-- The prime factors of `N` that are at most `q`. -/
def primePrefix (N q : ℕ) : Finset ℕ :=
  N.primeFactors.filter (· ≤ q)

/-- The Ahlswede-Khachatrian extremal candidate for `N` with cutoff prime `q`. -/
def ahlswedeKhachatrian (N q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun m ↦
    (∏ p ∈ primePrefix N q, p) ∣ m ∨ ∃ p ∈ primePrefix N q, 2 * p ∣ m

/-! ### Generalized Ahlswede-Khachatrian definitions (`I(n, Q)`, `O(n, Q)`, `P(A)`) -/

/-- `I(n, Q)`: subsets of `{1, ..., n}` with pairwise `gcd > 1` whose every element
is divisible by at least one prime in `Q`. -/
def IsQAdmissible (n : ℕ) (Q A : Finset ℕ) : Prop :=
  A ⊆ Finset.Icc 1 n ∧ (∀ a ∈ A, ∀ b ∈ A, 1 < Nat.gcd a b) ∧
    (∀ a ∈ A, ∃ q ∈ Q, q ∣ a)

/-- `f(n, Q)`: maximum cardinality of a set in `I(n, Q)`. -/
noncomputable def maxQCard (n : ℕ) (Q : Finset ℕ) : ℕ :=
  sSup {k | ∃ A : Finset ℕ, IsQAdmissible n Q A ∧ A.card = k}

/-- `O(n, Q)`: optimal sets in `I(n, Q)`. -/
def IsQOptimal (n : ℕ) (Q A : Finset ℕ) : Prop :=
  IsQAdmissible n Q A ∧ A.card = maxQCard n Q

/-- `M(G) ∩ [1, n]`: multiples of elements of `G` in `{1, ..., n}`. -/
def multiples (n : ℕ) (G : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m ↦ ∃ g ∈ G, g ∣ m

/-- `P(A)`: primitive (divisibility-minimal) elements of `A`. -/
def primitive (A : Finset ℕ) : Finset ℕ :=
  A.filter fun a ↦ ∀ b ∈ A, b ∣ a → b = a

/-- Squarefree radical of `m`: product of distinct prime factors of `m`. -/
def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- Largest prime factor of `m` (0 if `m ≤ 1`). -/
def maxPrime (m : ℕ) : ℕ :=
  m.primeFactors.sup id

/-- Largest prime factor of `m` outside `Q` (0 if none). -/
def maxPrimeOutside (Q : Finset ℕ) (m : ℕ) : ℕ :=
  (m.primeFactors \ Q).sup id

/-- Largest prime factor occurring in `G`. -/
def maxPrimeSet (G : Finset ℕ) : ℕ :=
  G.sup maxPrime

/-- Largest prime factor outside `Q` occurring in `G`. -/
def maxPrimeSetOutside (Q G : Finset ℕ) : ℕ :=
  G.sup (maxPrimeOutside Q)

/-- Generalized Ahlswede-Khachatrian set `H_q = M({2q_1, ..., 2q_j, q_1 ... q_j}) ∩ [1, n]`. -/
def akSet (n : ℕ) (Q : Finset ℕ) (q : ℕ) : Finset ℕ :=
  (Finset.Icc 1 n).filter fun m ↦
    (∏ p ∈ Q.filter (· ≤ q), p) ∣ m ∨ ∃ p ∈ Q.filter (· ≤ q), 2 * p ∣ m

/-- `φ(u, T)`: integers in `[1, ⌊u⌋]` coprime to every element of `T`. -/
def phiSet (u : ℚ) (T : Finset ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊u⌋₊).filter fun x ↦ ∀ p ∈ T, ¬ p ∣ x

/-! ### Basic properties of `rad`, `IsAdmissible`, `IsQAdmissible`, `maxCard`, `maxQCard` -/

lemma rad_dvd (m : ℕ) : rad m ∣ m := by
  unfold rad
  exact Nat.prod_primeFactors_dvd m

lemma rad_pos (m : ℕ) : 0 < rad m := by
  unfold rad
  exact Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos

lemma rad_le {m : ℕ} (hm : m ≠ 0) : rad m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (rad_dvd m)

lemma rad_squarefree (m : ℕ) : Squarefree (rad m) := by
  unfold rad
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hsq
  have h1 : p ∣ ∏ q ∈ m.primeFactors, q := dvd_trans (dvd_mul_right p p) hsq
  have hp_mem : p ∈ m.primeFactors := by
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h1
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    rwa [(Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq]
  have hprod : ∏ q ∈ m.primeFactors, q = p * ∏ q ∈ m.primeFactors.erase p, q :=
    (Finset.mul_prod_erase m.primeFactors id hp_mem).symm
  rw [hprod] at hsq
  have h2 : p ∣ ∏ q ∈ m.primeFactors.erase p, q := (mul_dvd_mul_iff_left hp.ne_zero).mp hsq
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h2
  have hq_mem : q ∈ m.primeFactors := Finset.mem_of_mem_erase hq
  have hq_ne : q ≠ p := Finset.ne_of_mem_erase hq
  have hq_prime := Nat.prime_of_mem_primeFactors hq_mem
  exact hq_ne ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq).symm

lemma primeFactors_rad {m : ℕ} (hm : m ≠ 0) : (rad m).primeFactors = m.primeFactors := by
  ext p
  simp only [Nat.mem_primeFactors, rad, ne_eq]
  constructor
  · rintro ⟨hp, hdvd, -⟩
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    have hq_prime := Nat.prime_of_mem_primeFactors hq
    rw [(Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hpq]
    exact Nat.mem_primeFactors.mp hq
  · rintro ⟨hp, hdvd, -⟩
    refine ⟨hp, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hdvd, hm⟩), ?_⟩
    exact (rad_pos m).ne'

lemma gcd_rad_eq_one_iff {a b : ℕ} (ha : a ≠ 0) :
    Nat.gcd (rad a) b = 1 ↔ Nat.gcd a b = 1 := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a b)
    have hpb : p ∣ b := dvd_trans hpd (Nat.gcd_dvd_right a b)
    have hpr : p ∣ rad a := Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpa, ha⟩)
    have hp1 : p ∣ 1 := h ▸ Nat.dvd_gcd hpr hpb
    exact hp.not_dvd_one hp1
  · intro h
    exact Nat.eq_one_of_dvd_one (h ▸ Nat.gcd_dvd_gcd_of_dvd_left b (rad_dvd a))

lemma squarefree_dvd_iff_primeFactors_subset {a b : ℕ} (ha : Squarefree a) (hb : b ≠ 0) :
    a ∣ b ↔ a.primeFactors ⊆ b.primeFactors := by
  constructor
  · intro h
    exact Nat.primeFactors_mono h hb
  · intro hsub
    have hrad : rad a = a := by
      unfold rad
      exact Nat.prod_primeFactors_of_squarefree ha
    rw [← hrad]
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id hsub) (rad_dvd b)

lemma maxCard_bddAbove (N : ℕ) :
    BddAbove {n | ∃ A : Finset ℕ, IsAdmissible N A ∧ A.card = n} := by
  refine ⟨N, ?_⟩
  rintro n ⟨A, hA, rfl⟩
  calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hA.1
    _ = N := by simp

lemma maxQCard_bddAbove (n : ℕ) (Q : Finset ℕ) :
    BddAbove {k | ∃ A : Finset ℕ, IsQAdmissible n Q A ∧ A.card = k} := by
  refine ⟨n, ?_⟩
  rintro k ⟨A, hA, rfl⟩
  calc A.card ≤ (Finset.Icc 1 n).card := Finset.card_le_card hA.1
    _ = n := by simp

lemma card_le_maxCard {N : ℕ} {A : Finset ℕ} (hA : IsAdmissible N A) :
    A.card ≤ maxCard N :=
  le_csSup (maxCard_bddAbove N) ⟨A, hA, rfl⟩

lemma card_le_maxQCard {n : ℕ} {Q A : Finset ℕ} (hA : IsQAdmissible n Q A) :
    A.card ≤ maxQCard n Q :=
  le_csSup (maxQCard_bddAbove n Q) ⟨A, hA, rfl⟩

lemma isQAdmissible_empty (n : ℕ) (Q : Finset ℕ) : IsQAdmissible n Q ∅ := by
  simp [IsQAdmissible]

lemma exists_optimal_Q (n : ℕ) (Q : Finset ℕ) : ∃ A : Finset ℕ, IsQOptimal n Q A := by
  have hne : {k | ∃ A : Finset ℕ, IsQAdmissible n Q A ∧ A.card = k}.Nonempty :=
    ⟨0, ∅, isQAdmissible_empty n Q, rfl⟩
  have hmem := Nat.sSup_mem hne (maxQCard_bddAbove n Q)
  obtain ⟨A, hA, hcard⟩ := hmem
  exact ⟨A, hA, hcard⟩

lemma ahlswedeKhachatrian_isAdmissible {N q : ℕ} (hq : q ∈ N.primeFactors) :
    IsAdmissible N (ahlswedeKhachatrian N q) := by
  have hN0 : N ≠ 0 := (Nat.mem_primeFactors.mp hq).2.2
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
  have hq_pref : q ∈ primePrefix N q := Finset.mem_filter.mpr ⟨hq, le_rfl⟩
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · simp only [ahlswedeKhachatrian, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hNpos, le_rfl⟩, Or.inl ?_⟩
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      (Nat.prod_primeFactors_dvd N)
  · intro a ha b hb _
    simp only [Finset.mem_coe, ahlswedeKhachatrian, Finset.mem_filter] at ha hb
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha.1).1
    rcases ha.2 with ha1 | ⟨p1, hp1, ha2⟩
    · rcases hb.2 with hb1 | ⟨p2, hp2, hb2⟩
      · have hqa : q ∣ a := dvd_trans (Finset.dvd_prod_of_mem _ hq_pref) ha1
        have hqb : q ∣ b := dvd_trans (Finset.dvd_prod_of_mem _ hq_pref) hb1
        have hqp := Nat.prime_of_mem_primeFactors hq
        exact lt_of_lt_of_le hqp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos)
          (Nat.dvd_gcd hqa hqb))
      · have hp2a : p2 ∣ a := dvd_trans (Finset.dvd_prod_of_mem _ hp2) ha1
        have hp2b : p2 ∣ b := dvd_trans (dvd_mul_left p2 2) hb2
        have hp2p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp2).1
        exact lt_of_lt_of_le hp2p.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos)
          (Nat.dvd_gcd hp2a hp2b))
    · rcases hb.2 with hb1 | ⟨p2, hp2, hb2⟩
      · have hp1a : p1 ∣ a := dvd_trans (dvd_mul_left p1 2) ha2
        have hp1b : p1 ∣ b := dvd_trans (Finset.dvd_prod_of_mem _ hp1) hb1
        have hp1p := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp1).1
        exact lt_of_lt_of_le hp1p.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos)
          (Nat.dvd_gcd hp1a hp1b))
      · have h2a : 2 ∣ a := dvd_trans (dvd_mul_right 2 p1) ha2
        have h2b : 2 ∣ b := dvd_trans (dvd_mul_right 2 p2) hb2
        exact lt_of_lt_of_le (by omega) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos)
          (Nat.dvd_gcd h2a h2b))

lemma isAdmissible_imp_isQAdmissible {N : ℕ} (hN : 2 ≤ N) {A : Finset ℕ} (hA : IsAdmissible N A) :
    IsQAdmissible N N.primeFactors A := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨hA.1, ?_, ?_⟩
  · intro a ha b hb
    by_cases hab : a = b
    · subst hab
      by_cases ha1 : a = 1
      · subst ha1
        have h1N : (1 : ℕ) ≠ N := by omega
        have := hA.2.2 ha hA.2.1 h1N
        simp at this
      · have ha0 : 1 ≤ a := (Finset.mem_Icc.mp (hA.1 ha)).1
        rw [Nat.gcd_self]
        omega
    · exact hA.2.2 ha hb hab
  · intro a ha
    by_cases haN : a = N
    · subst haN
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : a ≠ 1)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hN0⟩, hpd⟩
    · have hgcd : 1 < Nat.gcd a N := hA.2.2 ha hA.2.1 haN
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd a N ≠ 1)
      have hpa : p ∣ a := dvd_trans hpd (Nat.gcd_dvd_left a N)
      have hpN : p ∣ N := dvd_trans hpd (Nat.gcd_dvd_right a N)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpN, hN0⟩, hpa⟩

lemma maxCard_le_maxQCard {N : ℕ} (hN : 2 ≤ N) : maxCard N ≤ maxQCard N N.primeFactors := by
  have hne : {n | ∃ A : Finset ℕ, IsAdmissible N A ∧ A.card = n}.Nonempty := by
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
    have hp_mem : p ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, by omega⟩
    exact ⟨_, ahlswedeKhachatrian N p, ahlswedeKhachatrian_isAdmissible hp_mem, rfl⟩
  apply csSup_le hne
  rintro k ⟨A, hA, rfl⟩
  exact card_le_maxQCard (isAdmissible_imp_isQAdmissible hN hA)

/-! ### Easy even case of Erdős #534 (`2 ∣ N`) -/

lemma card_le_half_of_pairwise_gcd {k : ℕ} {A : Finset ℕ}
    (hsub : A ⊆ Finset.Icc 1 (2 * k))
    (hgcd : (A : Set ℕ).Pairwise fun a b ↦ 1 < Nat.gcd a b) :
    A.card ≤ k := by
  let f : ℕ → ℕ := fun a ↦ (a - 1) / 2
  have hinj : Set.InjOn f (A : Set ℕ) := by
    intro a ha b hb hfab
    by_contra hne
    have ha1 : 1 ≤ a := (Finset.mem_Icc.mp (hsub ha)).1
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (hsub hb)).1
    have hlt : 1 < Nat.gcd a b := hgcd ha hb hne
    have hdiff : (a = b + 1) ∨ (b = a + 1) := by
      dsimp [f] at hfab
      omega
    rcases hdiff with rfl | rfl
    · have h1 : Nat.gcd (b + 1) b = 1 := by
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left b)
      omega
    · have h1 : Nat.gcd a (a + 1) = 1 := by
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right a)
      omega
  have hmaps : A.image f ⊆ Finset.range k := by
    intro y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    have ha_icc := Finset.mem_Icc.mp (hsub ha)
    simp only [Finset.mem_range, f]
    omega
  calc A.card = (A.image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range k).card := Finset.card_le_card hmaps
    _ = k := Finset.card_range k

lemma erdos_534_even {N : ℕ} (hN : 2 ≤ N) (h2 : 2 ∣ N) :
    ∃ q ∈ N.primeFactors, IsAdmissible N (ahlswedeKhachatrian N q) ∧
      maxCard N = (ahlswedeKhachatrian N q).card := by
  have h2_mem : 2 ∈ N.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2, by omega⟩
  refine ⟨2, h2_mem, ahlswedeKhachatrian_isAdmissible h2_mem, ?_⟩
  obtain ⟨k, rfl⟩ := h2
  have hpref : primePrefix (2 * k) 2 = {2} := by
    ext p
    simp only [primePrefix, Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hp, hple⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have := hpp.two_le
      omega
    · rintro rfl
      exact ⟨h2_mem, le_rfl⟩
  have hak : ahlswedeKhachatrian (2 * k) 2 = (Finset.Icc 1 (2 * k)).filter (2 ∣ ·) := by
    ext m
    simp only [ahlswedeKhachatrian, hpref, Finset.mem_filter, Finset.prod_singleton,
      Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨hm, h | h⟩
      · exact ⟨hm, h⟩
      · exact ⟨hm, dvd_trans (dvd_mul_right 2 2) h⟩
    · rintro ⟨hm, h⟩
      exact ⟨hm, Or.inl h⟩
  have hcard : (ahlswedeKhachatrian (2 * k) 2).card = k := by
    rw [hak]
    have hbij : ((Finset.Icc 1 (2 * k)).filter (2 ∣ ·)) = (Finset.Icc 1 k).image (2 * ·) := by
      ext m
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨hm1, hmk⟩, ⟨j, rfl⟩⟩
        exact ⟨j, ⟨by omega, by omega⟩, rfl⟩
      · rintro ⟨j, ⟨hj1, hjk⟩, rfl⟩
        exact ⟨⟨by omega, by omega⟩, ⟨j, rfl⟩⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ by omega)]
    simp
  apply le_antisymm
  · have hne : {n | ∃ A : Finset ℕ, IsAdmissible (2 * k) A ∧ A.card = n}.Nonempty :=
      ⟨_, ahlswedeKhachatrian (2 * k) 2, ahlswedeKhachatrian_isAdmissible h2_mem, rfl⟩
    apply csSup_le hne
    rintro n ⟨A, hA, rfl⟩
    rw [hcard]
    exact card_le_half_of_pairwise_gcd hA.1 hA.2.2
  · exact card_le_maxCard (ahlswedeKhachatrian_isAdmissible h2_mem)

end JSP000428
