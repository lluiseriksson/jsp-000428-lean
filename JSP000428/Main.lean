import JSP000428.Compression
import JSP000428.PhiBound

open Finset

namespace JSP000428

/-! ### Helper lemmas for `akSet`, `multiples`, and `maxPrimeOutside` -/

lemma akSet_isQAdmissible {n : ℕ} {Q : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    {q : ℕ} (hq : q ∈ Q) : IsQAdmissible n Q (akSet n Q q) := by
  have hq_pref : q ∈ Q.filter (· ≤ q) := Finset.mem_filter.mpr ⟨hq, le_rfl⟩
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha b hb
    simp only [akSet, Finset.mem_filter] at ha hb
    have ha_pos : 0 < a := (Finset.mem_Icc.mp ha.1).1
    rcases ha.2 with ha1 | ⟨p1, hp1, ha2⟩
    · rcases hb.2 with hb1 | ⟨p2, hp2, hb2⟩
      · have hqa : q ∣ a := dvd_trans (Finset.dvd_prod_of_mem _ hq_pref) ha1
        have hqb : q ∣ b := dvd_trans (Finset.dvd_prod_of_mem _ hq_pref) hb1
        exact lt_of_lt_of_le (hQ q hq).one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos)
          (Nat.dvd_gcd hqa hqb))
      · have hp2a : p2 ∣ a := dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr hp2)) ha1
        have hp2b : p2 ∣ b := dvd_trans (dvd_mul_left p2 2) hb2
        exact lt_of_lt_of_le (hQ p2 hp2.1).one_lt
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos) (Nat.dvd_gcd hp2a hp2b))
    · rcases hb.2 with hb1 | ⟨p2, hp2, hb2⟩
      · have hp1a : p1 ∣ a := dvd_trans (dvd_mul_left p1 2) ha2
        have hp1b : p1 ∣ b := dvd_trans (Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr hp1)) hb1
        exact lt_of_lt_of_le (hQ p1 hp1.1).one_lt
          (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos) (Nat.dvd_gcd hp1a hp1b))
      · have h2a : 2 ∣ a := dvd_trans (dvd_mul_right 2 p1) ha2
        have h2b : 2 ∣ b := dvd_trans (dvd_mul_right 2 p2) hb2
        exact lt_of_lt_of_le (by omega) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left b ha_pos)
          (Nat.dvd_gcd h2a h2b))
  · intro a ha
    simp only [akSet, Finset.mem_filter] at ha
    rcases ha.2 with ha1 | ⟨p, hp, ha2⟩
    · exact ⟨q, hq, dvd_trans (Finset.dvd_prod_of_mem _ hq_pref) ha1⟩
    · exact ⟨p, hp.1, dvd_trans (dvd_mul_left p 2) ha2⟩

lemma multiples_union (n : ℕ) (G1 G2 : Finset ℕ) :
    multiples n (G1 ∪ G2) = multiples n G1 ∪ multiples n G2 := by
  ext m
  simp only [multiples, Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hm, g, hg | hg, hgm⟩
    · exact Or.inl ⟨hm, g, hg, hgm⟩
    · exact Or.inr ⟨hm, g, hg, hgm⟩
  · rintro (⟨hm, g, hg, hgm⟩ | ⟨hm, g, hg, hgm⟩)
    · exact ⟨hm, g, Or.inl hg, hgm⟩
    · exact ⟨hm, g, Or.inr hg, hgm⟩

lemma multiples_isQAdmissible_of_gen {n : ℕ} {Q G : Finset ℕ}
    (hgcd : ∀ g1 ∈ G, ∀ g2 ∈ G, 1 < Nat.gcd g1 g2)
    (hQgen : ∀ g ∈ G, ∃ q ∈ Q, q ∣ g) :
    IsQAdmissible n Q (multiples n G) := by
  refine ⟨Finset.filter_subset _ _, ?_, ?_⟩
  · intro a ha b hb
    obtain ⟨ha_icc, g1, hg1, hg1a⟩ := Finset.mem_filter.mp ha
    obtain ⟨_, g2, hg2, hg2b⟩ := Finset.mem_filter.mp hb
    have h1 : 1 < Nat.gcd g1 g2 := hgcd g1 hg1 g2 hg2
    have hpos : 0 < Nat.gcd a b := Nat.gcd_pos_of_pos_left b (Finset.mem_Icc.mp ha_icc).1
    exact lt_of_lt_of_le h1 (Nat.le_of_dvd hpos
      (Nat.dvd_gcd (dvd_trans (Nat.gcd_dvd_left g1 g2) hg1a) (dvd_trans (Nat.gcd_dvd_right g1 g2) hg2b)))
  · intro a ha
    obtain ⟨_, g, hg, hga⟩ := Finset.mem_filter.mp ha
    obtain ⟨q, hqQ, hqg⟩ := hQgen g hg
    exact ⟨q, hqQ, dvd_trans hqg hga⟩

lemma exists_mem_eq_maxPrimeOutside {Q : Finset ℕ} {m : ℕ} (hpos : 0 < maxPrimeOutside Q m) :
    maxPrimeOutside Q m ∈ m.primeFactors \ Q := by
  have hne : (m.primeFactors \ Q).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [maxPrimeOutside, hemp] at hpos
  obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup (m.primeFactors \ Q) hne id
  change (m.primeFactors \ Q).sup id ∈ m.primeFactors \ Q
  rwa [hpeq]

lemma exists_mem_eq_maxPrimeSetOutside {Q G : Finset ℕ} (hpos : 0 < maxPrimeSetOutside Q G) :
    ∃ a ∈ G, maxPrimeOutside Q a = maxPrimeSetOutside Q G := by
  have hne : G.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [maxPrimeSetOutside, hemp] at hpos
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup G hne (maxPrimeOutside Q)
  exact ⟨a, ha, haeq.symm⟩

lemma exists_mem_eq_maxPrimeSet {G : Finset ℕ} (hpos : 0 < maxPrimeSet G) :
    ∃ a ∈ G, maxPrime a = maxPrimeSet G := by
  have hne : G.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    simp [maxPrimeSet, hemp] at hpos
  obtain ⟨a, ha, haeq⟩ := Finset.exists_mem_eq_sup G hne maxPrime
  exact ⟨a, ha, haeq.symm⟩

/-! ### Section 5, Part 1: Proving `p^+(P(A), Q) ≤ 2` (equation (5.1)) -/

theorem exists_optimal_maxPrimeOutside_le_two {n : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (_h2Q : 2 ∉ Q) (hn : ∏ q ∈ Q, q ≤ n) :
    ∃ A : Finset ℕ, IsQOptimal n Q A ∧ maxPrimeSetOutside Q (primitive A) ≤ 2 := by
  classical
  -- Minimize `maxPrimeSetOutside Q (primitive B)` over all `B ∈ O(n, Q)`
  let optSets : Finset (Finset ℕ) := (Finset.Icc 1 n).powerset.filter (IsQOptimal n Q)
  have hopt_ne : optSets.Nonempty := by
    obtain ⟨B, hB⟩ := exists_optimal_Q n Q
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1.1, hB⟩⟩
  obtain ⟨B0, hB0_mem, hB0_min⟩ :=
    Finset.exists_min_image optSets (fun B ↦ maxPrimeSetOutside Q (primitive B)) hopt_ne
  set ps := maxPrimeSetOutside Q (primitive B0)
  have hmin_le : ∀ B : Finset ℕ, IsQOptimal n Q B → ps ≤ maxPrimeSetOutside Q (primitive B) := by
    intro B hB
    exact hB0_min B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1.1, hB⟩)
  -- Pick `A ∈ O_1(n, Q) ∩ C(Q)` via Universal Lemma 1
  obtain ⟨A, hAopt, hAps_le, hAcomp⟩ := exists_optimal_compressed_of_prop hQ
    (fun B ↦ maxPrimeSetOutside Q (primitive B) ≤ ps)
    ⟨B0, (Finset.mem_filter.mp hB0_mem).2, le_rfl⟩
    (fun B p q hBopt hBp hp hq hpq hallow ↦
      le_trans (leftPush_maxPrimeSetOutside_le hQ hp hq hpq hallow (by tauto) hBopt) hBp)
  have hAps : maxPrimeSetOutside Q (primitive A) = ps := le_antisymm hAps_le (hmin_le A hAopt)
  by_cases hps2 : ps ≤ 2
  · exact ⟨A, hAopt, hAps.symm ▸ hps2⟩
  -- Suppose for contradiction `3 ≤ ps`!
  exfalso
  have hps3 : 3 ≤ ps := by omega
  obtain ⟨a0, ha0P, ha0_eq⟩ := exists_mem_eq_maxPrimeSetOutside (by omega : 0 < maxPrimeSetOutside Q (primitive A))
  rw [hAps] at ha0_eq
  have hps_mem : ps ∈ a0.primeFactors \ Q := ha0_eq ▸ exists_mem_eq_maxPrimeOutside (by omega)
  have hps_prime : ps.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hps_mem).1
  have hps_notQ : ps ∉ Q := (Finset.mem_sdiff.mp hps_mem).2
  have hApos : ∀ a ∈ A, 0 < a := fun a ha ↦ (Finset.mem_Icc.mp (hAopt.1.1 ha)).1
  have hAeq : multiples n (primitive A) = A := multiples_primitive_eq hAopt
  -- Partition `P(A) = R_low ∪ R_s`
  let R_low := (primitive A).filter fun a ↦ maxPrimeOutside Q a < ps
  let R_s := (primitive A).filter fun a ↦ maxPrimeOutside Q a = ps
  have hP_union : primitive A = R_low ∪ R_s := by
    ext a
    simp only [R_low, R_s, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro ha
      have hle : maxPrimeOutside Q a ≤ ps := hAps ▸ Finset.le_sup (f := maxPrimeOutside Q) ha
      by_cases heq : maxPrimeOutside Q a = ps
      · exact Or.inr ⟨ha, heq⟩
      · exact Or.inl ⟨ha, by omega⟩
    · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hRs_dvd : ∀ b ∈ R_s, ps ∣ b := by
    intro b hb
    have hf := Finset.mem_filter.mp hb
    have hmem := exists_mem_eq_maxPrimeOutside (by omega : 0 < maxPrimeOutside Q b)
    rw [hf.2] at hmem
    exact Nat.dvd_of_mem_primeFactors (Finset.mem_sdiff.mp hmem).1
  have hRlow_not_dvd : ∀ b ∈ R_low, ¬ ps ∣ b := by
    intro b hb hpsb
    have hf := Finset.mem_filter.mp hb
    have hb0 : b ≠ 0 := (hApos b (primitive_subset A hf.1)).ne'
    have hmem : ps ∈ b.primeFactors \ Q :=
      Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hps_prime, hpsb, hb0⟩, hps_notQ⟩
    have hle : ps ≤ maxPrimeOutside Q b := Finset.le_sup (f := id) hmem
    omega
  -- Split `R_s` and `K = A \ M(R_low)` by parity
  let R_s0 := R_s.filter (2 ∣ ·)
  let R_s1 := R_s.filter (¬ 2 ∣ ·)
  let G_s0 := R_s0.image (· / ps)
  let G_s1 := R_s1.image (· / ps)
  let K := A \ multiples n R_low
  let K0 := K.filter (2 ∣ ·)
  let K1 := K.filter (¬ 2 ∣ ·)
  have hK_split : K.card = K0.card + K1.card :=
    (Finset.card_filter_add_card_filter_not (s := K) (p := (2 ∣ ·))).symm
  -- Lemma 5(1)-(2): `b ∈ R_s1` cannot divide `a ∈ K0`, and `b ∈ R_s0` cannot divide `a ∈ K1`
  have hK0_eq : K0 ⊆ multiples n R_s0 \ multiples n R_low := by
    intro a ha
    have haK := (Finset.mem_filter.mp ha).1
    have h2a : 2 ∣ a := (Finset.mem_filter.mp ha).2
    have haA : a ∈ A := (Finset.mem_sdiff.mp haK).1
    have ha_notLow : a ∉ multiples n R_low := (Finset.mem_sdiff.mp haK).2
    rw [Finset.mem_sdiff]
    refine ⟨?_, ha_notLow⟩
    have haM : a ∈ multiples n (primitive A) := hAeq.symm ▸ haA
    obtain ⟨ha_icc, b, hbP, hba⟩ := Finset.mem_filter.mp haM
    have hbRs : b ∈ R_s := by
      rcases Finset.mem_union.mp (hP_union ▸ hbP) with hlow | hrs
      · exact absurd (Finset.mem_filter.mpr ⟨ha_icc, b, hlow, hba⟩) ha_notLow
      · exact hrs
    have h2b : 2 ∣ b := by
      by_contra h2b_not
      have hb_sq := primitive_squarefree hQ hAopt hbP
      have hpsb := hRs_dvd b hbRs
      obtain ⟨hswap_eq, hb_qeq⟩ := swapPQ_squarefree_eq Nat.prime_two hps_prime (by omega) hb_sq hpsb h2b_not
      have hswap_in : swapPQ 2 ps b ∈ A :=
        hAcomp 2 ps Nat.prime_two hps_prime (by omega) (Or.inl hps_notQ) b (primitive_subset A hbP) hpsb h2b_not
      have hswap_dvd_a : swapPQ 2 ps b ∣ a := by
        rw [hswap_eq]
        have h1 : b / ps ∣ a := dvd_trans (Nat.div_dvd_of_dvd hpsb) hba
        have hcop : Nat.Coprime (b / ps) 2 :=
          (Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦ h2b_not (hb_qeq ▸ dvd_mul_of_dvd_left h ps)).symm
        exact hcop.mul_dvd_of_dvd_of_dvd h1 h2a
      obtain ⟨m, hmP, hmswap⟩ := primitive_dvd_of_mem hApos hswap_in
      have hm_not_ps : ¬ ps ∣ m := fun hpsm ↦
        swapPQ_not_dvd_q Nat.prime_two hps_prime (by omega) hb_sq.ne_zero hpsb h2b_not (dvd_trans hpsm hmswap)
      have hm_low : m ∈ R_low := by
        rcases Finset.mem_union.mp (hP_union ▸ hmP) with hlow | hrs
        · exact hlow
        · exact absurd (hRs_dvd m hrs) hm_not_ps
      exact ha_notLow (Finset.mem_filter.mpr ⟨ha_icc, m, hm_low, dvd_trans hmswap hswap_dvd_a⟩)
    exact Finset.mem_filter.mpr ⟨ha_icc, b, Finset.mem_filter.mpr ⟨hbRs, h2b⟩, hba⟩
  have hK1_eq : K1 ⊆ multiples n R_s1 \ multiples n R_low := by
    intro a ha
    have haK := (Finset.mem_filter.mp ha).1
    have h2a_not : ¬ 2 ∣ a := (Finset.mem_filter.mp ha).2
    have haA : a ∈ A := (Finset.mem_sdiff.mp haK).1
    have ha_notLow : a ∉ multiples n R_low := (Finset.mem_sdiff.mp haK).2
    rw [Finset.mem_sdiff]
    refine ⟨?_, ha_notLow⟩
    have haM : a ∈ multiples n (primitive A) := hAeq.symm ▸ haA
    obtain ⟨ha_icc, b, hbP, hba⟩ := Finset.mem_filter.mp haM
    have hbRs : b ∈ R_s := by
      rcases Finset.mem_union.mp (hP_union ▸ hbP) with hlow | hrs
      · exact absurd (Finset.mem_filter.mpr ⟨ha_icc, b, hlow, hba⟩) ha_notLow
      · exact hrs
    have h2b_not : ¬ 2 ∣ b := fun h2b ↦ h2a_not (dvd_trans h2b hba)
    exact Finset.mem_filter.mpr ⟨ha_icc, b, Finset.mem_filter.mpr ⟨hbRs, h2b_not⟩, hba⟩
  -- Lemma 5(3)-(4): `multiples n (R_low ∪ G_s0)` and `multiples n (R_low ∪ G_s1)` are `IsQAdmissible n Q`
  have hG_props : ∀ (Rsub : Finset ℕ), Rsub ⊆ R_s →
      ∀ m ∈ Rsub.image (· / ps),
        1 ≤ m ∧ m * ps ∈ Rsub ∧ (∃ q ∈ Q, q ∣ m) ∧ maxPrimeOutside Q m < ps := by
    intro Rsub hRsub m hm
    obtain ⟨b, hbR, rfl⟩ := Finset.mem_image.mp hm
    have hbRs : b ∈ R_s := hRsub hbR
    have hbP : b ∈ primitive A := (Finset.mem_filter.mp hbRs).1
    have hb_sq := primitive_squarefree hQ hAopt hbP
    have hpsb := hRs_dvd b hbRs
    have hmul : b / ps * ps = b := Nat.div_mul_cancel hpsb
    obtain ⟨q, hqQ, hqb⟩ := hAopt.1.2.2 b (primitive_subset A hbP)
    have hq_ne_ps : q ≠ ps := fun h ↦ hps_notQ (h ▸ hqQ)
    have hqm : q ∣ b / ps := by
      rw [← hmul] at hqb
      rcases (hQ q hqQ).dvd_mul.mp hqb with h1 | h2
      · exact h1
      · exact absurd ((Nat.prime_dvd_prime_iff_eq (hQ q hqQ) hps_prime).mp h2) hq_ne_ps
    have hm1 : 1 ≤ b / ps := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; exact hb_sq.ne_zero hmul.symm
    have hmax_lt : maxPrimeOutside Q (b / ps) < ps := by
      have hnot_ps : ¬ ps ∣ b / ps := fun h ↦
        (Nat.squarefree_iff_prime_squarefree.mp hb_sq) ps hps_prime (hmul ▸ mul_dvd_mul_right h ps)
      by_cases h0 : maxPrimeOutside Q (b / ps) = 0
      · omega
      · have hmem := exists_mem_eq_maxPrimeOutside (by omega : 0 < maxPrimeOutside Q (b / ps))
        have hr_pf := (Finset.mem_sdiff.mp hmem).1
        have hr_notQ := (Finset.mem_sdiff.mp hmem).2
        have hr_p := Nat.prime_of_mem_primeFactors hr_pf
        have hr_d := Nat.dvd_of_mem_primeFactors hr_pf
        have hr_ne : maxPrimeOutside Q (b / ps) ≠ ps := by intro h; rw [h] at hr_d; exact hnot_ps hr_d
        have hr_in_b : maxPrimeOutside Q (b / ps) ∈ b.primeFactors \ Q :=
          Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr_p, dvd_trans hr_d (Nat.div_dvd_of_dvd hpsb), hb_sq.ne_zero⟩, hr_notQ⟩
        have hle : maxPrimeOutside Q (b / ps) ≤ maxPrimeOutside Q b := Finset.le_sup (f := id) hr_in_b
        have hbeq := (Finset.mem_filter.mp hbRs).2
        omega
    exact ⟨hm1, hmul.symm ▸ hbR, ⟨q, hqQ, hqm⟩, hmax_lt⟩
  have hcross_gcd : ∀ (Rsub : Finset ℕ), Rsub ⊆ R_s →
      ∀ c ∈ R_low, ∀ m ∈ Rsub.image (· / ps), 1 < Nat.gcd c m := by
    intro Rsub hRsub c hc m hm
    obtain ⟨hm1, hmp_in, _, _⟩ := hG_props Rsub hRsub m hm
    have hcP : c ∈ primitive A := (Finset.mem_filter.mp hc).1
    have hmpP : m * ps ∈ primitive A := (Finset.mem_filter.mp (hRsub hmp_in)).1
    have hgt : 1 < Nat.gcd c (m * ps) := hAopt.1.2.1 c (primitive_subset A hcP) (m * ps) (primitive_subset A hmpP)
    have hcop_cps : Nat.Coprime c ps := (hps_prime.coprime_iff_not_dvd.mpr (hRlow_not_dvd c hc)).symm
    have hgcd_eq : Nat.gcd c (m * ps) = Nat.gcd c m := by
      rw [Nat.gcd_comm, hcop_cps.symm.gcd_mul_right_cancel m, Nat.gcd_comm]
    omega
  have hA0_adm : IsQAdmissible n Q (multiples n (R_low ∪ G_s0)) := by
    apply multiples_isQAdmissible_of_gen
    · intro x hx y hy
      rcases Finset.mem_union.mp hx with hxL | hxG <;> rcases Finset.mem_union.mp hy with hyL | hyG
      · exact hAopt.1.2.1 x (primitive_subset A (Finset.mem_filter.mp hxL).1)
          y (primitive_subset A (Finset.mem_filter.mp hyL).1)
      · exact hcross_gcd R_s0 (Finset.filter_subset _ _) x hxL y hyG
      · rw [Nat.gcd_comm]; exact hcross_gcd R_s0 (Finset.filter_subset _ _) y hyL x hxG
      · obtain ⟨hx1, hxmp, _, _⟩ := hG_props R_s0 (Finset.filter_subset _ _) x hxG
        obtain ⟨_, hymp, _, _⟩ := hG_props R_s0 (Finset.filter_subset _ _) y hyG
        have h2x : 2 ∣ x := by
          have h := (Finset.mem_filter.mp hxmp).2
          rcases Nat.prime_two.dvd_mul.mp h with h1 | h2
          · exact h1
          · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hps_prime).mp h2) (by omega)
        have h2y : 2 ∣ y := by
          have h := (Finset.mem_filter.mp hymp).2
          rcases Nat.prime_two.dvd_mul.mp h with h1 | h2
          · exact h1
          · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hps_prime).mp h2) (by omega)
        exact lt_of_lt_of_le (by omega) (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx1) (Nat.dvd_gcd h2x h2y))
    · intro x hx
      rcases Finset.mem_union.mp hx with hxL | hxG
      · exact hAopt.1.2.2 x (primitive_subset A (Finset.mem_filter.mp hxL).1)
      · exact (hG_props R_s0 (Finset.filter_subset _ _) x hxG).2.2.1
  have hA1_adm : IsQAdmissible n Q (multiples n (R_low ∪ G_s1)) := by
    apply multiples_isQAdmissible_of_gen
    · intro x hx y hy
      rcases Finset.mem_union.mp hx with hxL | hxG <;> rcases Finset.mem_union.mp hy with hyL | hyG
      · exact hAopt.1.2.1 x (primitive_subset A (Finset.mem_filter.mp hxL).1)
          y (primitive_subset A (Finset.mem_filter.mp hyL).1)
      · exact hcross_gcd R_s1 (Finset.filter_subset _ _) x hxL y hyG
      · rw [Nat.gcd_comm]; exact hcross_gcd R_s1 (Finset.filter_subset _ _) y hyL x hxG
      · obtain ⟨hx1, hxmp, _, _⟩ := hG_props R_s1 (Finset.filter_subset _ _) x hxG
        obtain ⟨hy1, hymp, _, _⟩ := hG_props R_s1 (Finset.filter_subset _ _) y hyG
        have hxP : x * ps ∈ primitive A := (Finset.mem_filter.mp (Finset.mem_filter.mp hxmp).1).1
        have hyP : y * ps ∈ primitive A := (Finset.mem_filter.mp (Finset.mem_filter.mp hymp).1).1
        have h2x_not : ¬ 2 ∣ x * ps := (Finset.mem_filter.mp hxmp).2
        have h2y_not : ¬ 2 ∣ y * ps := (Finset.mem_filter.mp hymp).2
        have hx_sq := primitive_squarefree hQ hAopt hxP
        have hps_x : ps ∣ x * ps := dvd_mul_left ps x
        obtain ⟨hswap_eq, _⟩ := swapPQ_squarefree_eq Nat.prime_two hps_prime (by omega) hx_sq hps_x h2x_not
        have h2x_in : x * 2 ∈ A := by
          have h1 := hAcomp 2 ps Nat.prime_two hps_prime (by omega) (Or.inl hps_notQ)
            (x * ps) (primitive_subset A hxP) hps_x h2x_not
          rwa [hswap_eq, Nat.mul_div_cancel x hps_prime.pos] at h1
        have hgt : 1 < Nat.gcd (x * 2) (y * ps) := hAopt.1.2.1 (x * 2) h2x_in (y * ps) (primitive_subset A hyP)
        have hcop_2 : Nat.Coprime 2 (y * ps) := Nat.prime_two.coprime_iff_not_dvd.mpr h2y_not
        have hps_not_x : ¬ ps ∣ x := fun h ↦
          (Nat.squarefree_iff_prime_squarefree.mp hx_sq) ps hps_prime (mul_dvd_mul_right h ps)
        have hcop_ps : Nat.Coprime x ps := (hps_prime.coprime_iff_not_dvd.mpr hps_not_x).symm
        have hgcd1 : Nat.gcd (x * 2) (y * ps) = Nat.gcd x (y * ps) := hcop_2.gcd_mul_right_cancel x
        have hgcd2 : Nat.gcd x (y * ps) = Nat.gcd x y := by
          rw [Nat.gcd_comm, hcop_ps.symm.gcd_mul_right_cancel y, Nat.gcd_comm]
        omega
    · intro x hx
      rcases Finset.mem_union.mp hx with hxL | hxG
      · exact hAopt.1.2.2 x (primitive_subset A (Finset.mem_filter.mp hxL).1)
      · exact (hG_props R_s1 (Finset.filter_subset _ _) x hxG).2.2.1
  -- Key Lemma 6 + Theorem 3 step: for EITHER `Rsub ∈ {R_s0, R_s1}` and `Ksub ⊆ M(Rsub) \ M(R_low)`,
  -- `2 * Ksub.card ≤ (multiples n (Rsub.image (· / ps)) \ multiples n R_low).card`!
  have h_double : ∀ (Rsub Ksub : Finset ℕ), Rsub ⊆ R_s →
      Ksub ⊆ multiples n Rsub \ multiples n R_low →
      2 * Ksub.card ≤ (multiples n (Rsub.image (· / ps)) \ multiples n R_low).card := by
    intro Rsub Ksub hRsub hKsub
    -- Signature `sig a`: product of prime factors of `a` that are `≤ ps` or in `Q`
    let sig : ℕ → ℕ := fun a ↦ ∏ p ∈ a.primeFactors.filter (fun p ↦ p ≤ ps ∨ p ∈ Q), p
    let Z := Ksub.image sig
    let T1 : ℕ → Finset ℕ := fun astar ↦ ((Finset.range ps).filter Nat.Prime) \ astar.primeFactors
    let T2 : ℕ → Finset ℕ := fun astar ↦ (Q.filter (ps < ·)) \ astar.primeFactors
    -- Properties of every `a* ∈ Z`
    have hZ_props : ∀ astar ∈ Z,
        1 ≤ astar ∧ astar ≤ n ∧ Squarefree astar ∧ ps ∣ astar ∧
        (∀ p ∈ astar.primeFactors, p ≤ ps ∨ p ∈ Q) ∧
        (∃ g ∈ Rsub, g ∣ astar) ∧
        (∀ m ∈ R_low, ¬ m ∣ astar) := by
      intro astar hastar
      obtain ⟨a, haK, rfl⟩ := Finset.mem_image.mp hastar
      have haM := (Finset.mem_sdiff.mp (hKsub haK)).1
      have ha_notLow := (Finset.mem_sdiff.mp (hKsub haK)).2
      obtain ⟨ha_icc, g, hgR, hga⟩ := Finset.mem_filter.mp haM
      have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha_icc).1; omega
      have hsig_dvd : sig a ∣ a :=
        dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (rad_dvd a)
      have hsig_pos : 0 < sig a :=
        Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
      have hsig_sq : Squarefree (sig a) := (rad_squarefree a).squarefree_of_dvd
        (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
      have hsig_pf : (sig a).primeFactors = a.primeFactors.filter (fun p ↦ p ≤ ps ∨ p ∈ Q) := by
        ext p
        simp only [Nat.mem_primeFactors, Finset.mem_filter, ne_eq]
        constructor
        · rintro ⟨hp, hpd, -⟩
          obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpd
          have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
          rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
          exact ⟨Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
        · rintro ⟨⟨hp, hpa, -⟩, hcond⟩
          refine ⟨hp, Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
            ⟨Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩, hcond⟩), hsig_pos.ne'⟩
      have hgP : g ∈ primitive A := (Finset.mem_filter.mp (hRsub hgR)).1
      have hg_sq := primitive_squarefree hQ hAopt hgP
      have hg_dvd_sig : g ∣ sig a := by
        rw [squarefree_dvd_iff_primeFactors_subset hg_sq hsig_pos.ne', hsig_pf]
        intro p hp
        refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hga ha0 hp, ?_⟩
        by_cases hpQ : p ∈ Q
        · exact Or.inr hpQ
        · left
          have hmem : p ∈ g.primeFactors \ Q := Finset.mem_sdiff.mpr ⟨hp, hpQ⟩
          have hle : p ≤ maxPrimeOutside Q g := Finset.le_sup (f := id) hmem
          have hgeq := (Finset.mem_filter.mp (hRsub hgR)).2
          omega
      refine ⟨hsig_pos, le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp ha_icc).1 hsig_dvd)
        (Finset.mem_Icc.mp ha_icc).2, hsig_sq, dvd_trans (hRs_dvd g (hRsub hgR)) hg_dvd_sig, ?_,
        ⟨g, hgR, hg_dvd_sig⟩, ?_⟩
      · intro p hp; rw [hsig_pf] at hp; exact (Finset.mem_filter.mp hp).2
      · intro m hmL hmsig
        exact ha_notLow (Finset.mem_filter.mpr ⟨ha_icc, m, hmL, dvd_trans hmsig hsig_dvd⟩)
    -- Upper bound: `Ksub.card ≤ ∑ a* ∈ Z, (phiSet (n / a*) (T1 a* ∪ T2 a*)).card`
    have hK_ub : Ksub.card ≤ ∑ astar ∈ Z, (phiSet ((n : ℚ) / (astar : ℚ)) (T1 astar ∪ T2 astar)).card := by
      let f : ℕ → Σ _ : ℕ, ℕ := fun a ↦ ⟨sig a, a / sig a⟩
      have hf_maps : Ksub.image f ⊆ Z.sigma (fun astar ↦ phiSet ((n : ℚ) / (astar : ℚ)) (T1 astar ∪ T2 astar)) := by
        intro x hx
        obtain ⟨a, haK, rfl⟩ := Finset.mem_image.mp hx
        have ha_icc : a ∈ Finset.Icc 1 n := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hKsub haK)).1).1
        have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha_icc).1; omega
        have hsig_in : sig a ∈ Z := Finset.mem_image_of_mem sig haK
        obtain ⟨hsig1, _, _, _, _, _, _⟩ := hZ_props (sig a) hsig_in
        have hsig_dvd : sig a ∣ a :=
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (rad_dvd a)
        have hmul : sig a * (a / sig a) = a := Nat.mul_div_cancel' hsig_dvd
        have hc1 : 1 ≤ a / sig a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; exact ha0 hmul.symm
        have hc_le : a / sig a ≤ ⌊(n : ℚ) / (sig a : ℚ)⌋₊ := by
          rw [floor_div_nat_eq (by positivity) hsig1, Nat.floor_natCast, Nat.le_div_iff_mul_le hsig1]
          rw [mul_comm, hmul]; exact (Finset.mem_Icc.mp ha_icc).2
        rw [Finset.mem_sigma]
        refine ⟨hsig_in, mem_phiSet_iff.mpr ⟨hc1, hc_le, fun p hp hpc ↦ ?_⟩⟩
        have hpa : p ∣ a := dvd_trans hpc (Nat.div_dvd_of_dvd hsig_dvd)
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hpp := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
          have hplt := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
          have hp_not := (Finset.mem_sdiff.mp h1).2
          have hp_in_sig : p ∈ (sig a).primeFactors := by
            refine Nat.mem_primeFactors.mpr ⟨hpp, Finset.dvd_prod_of_mem id ?_, by omega⟩
            exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpa, ha0⟩, Or.inl hplt.le⟩
          exact hp_not hp_in_sig
        · have hpQ := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).1
          have hpp := hQ p hpQ
          have hp_not := (Finset.mem_sdiff.mp h2).2
          have hp_in_sig : p ∈ (sig a).primeFactors := by
            refine Nat.mem_primeFactors.mpr ⟨hpp, Finset.dvd_prod_of_mem id ?_, by omega⟩
            exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpa, ha0⟩, Or.inr hpQ⟩
          exact hp_not hp_in_sig
      have hf_inj : Set.InjOn f (Ksub : Set ℕ) := by
        intro a1 ha1 a2 ha2 hfeq
        have hd1 : sig a1 ∣ a1 :=
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (rad_dvd a1)
        have hd2 : sig a2 ∣ a2 :=
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (rad_dvd a2)
        have hfst : sig a1 = sig a2 := congrArg Sigma.fst hfeq
        have hsnd : a1 / sig a1 = a2 / sig a2 := by simpa [f] using congrArg Sigma.snd hfeq
        calc a1 = sig a1 * (a1 / sig a1) := (Nat.mul_div_cancel' hd1).symm
          _ = sig a2 * (a2 / sig a2) := by rw [hsnd, hfst]
          _ = a2 := Nat.mul_div_cancel' hd2
      calc Ksub.card = (Ksub.image f).card := (Finset.card_image_of_injOn hf_inj).symm
        _ ≤ (Z.sigma _).card := Finset.card_le_card hf_maps
        _ = ∑ astar ∈ Z, _ := Finset.card_sigma Z _
    -- Lower bound: `∑ a* ∈ Z, (phiSet (n / a* * ps) (T1 a* ∪ T2 a*)).card ≤ (M(Gsub) \ M(R_low)).card`
    have hG_lb : ∑ astar ∈ Z, (phiSet ((n : ℚ) / (astar : ℚ) * (ps : ℚ)) (T1 astar ∪ T2 astar)).card ≤
        (multiples n (Rsub.image (· / ps)) \ multiples n R_low).card := by
      let g : (Σ _ : ℕ, ℕ) → ℕ := fun x ↦ (x.1 / ps) * x.2
      -- Key prime-factor recovery lemma: `(a* / ps) * c` has prime factors in `{p < ps} ∪ Q` equal to `a*.primeFactors.erase ps`!
      have hpf_recover : ∀ astar ∈ Z, ∀ c ∈ phiSet ((n : ℚ) / (astar : ℚ) * (ps : ℚ)) (T1 astar ∪ T2 astar),
          ((astar / ps) * c).primeFactors.filter (fun p ↦ p < ps ∨ p ∈ Q) = astar.primeFactors.erase ps := by
        intro astar hastar c hc
        obtain ⟨h1, _, hsq, hpsa, hpf_a, _, _⟩ := hZ_props astar hastar
        obtain ⟨hc1, _, hcT⟩ := mem_phiSet_iff.mp hc
        have hbmul : astar / ps * ps = astar := Nat.div_mul_cancel hpsa
        have hb0 : astar / ps ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hbmul; omega
        have hbc0 : (astar / ps) * c ≠ 0 := mul_ne_zero hb0 (by omega)
        have hps_not_b : ¬ ps ∣ astar / ps := fun h ↦
          (Nat.squarefree_iff_prime_squarefree.mp hsq) ps hps_prime (hbmul ▸ mul_dvd_mul_right h ps)
        ext p
        simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
        constructor
        · rintro ⟨⟨hp, hpbc, -⟩, hcond⟩
          have hp_ne_ps : p ≠ ps := by
            rintro rfl
            rcases hcond with hlt | hQ'
            · exact lt_irrefl _ hlt
            · exact hps_notQ hQ'
          refine ⟨hp_ne_ps, hp, ?_, by omega⟩
          rcases hp.dvd_mul.mp hpbc with hpb | hpc
          · exact dvd_trans hpb (Nat.div_dvd_of_dvd hpsa)
          · by_contra hpa_not
            have hp_not_pf : p ∉ astar.primeFactors := fun h ↦ hpa_not (Nat.dvd_of_mem_primeFactors h)
            rcases hcond with hlt | hpQ
            · exact hcT p (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩, hp_not_pf⟩)) hpc
            · by_cases hlt : p < ps
              · exact hcT p (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp⟩, hp_not_pf⟩)) hpc
              · exact hcT p (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
                  ⟨Finset.mem_filter.mpr ⟨hpQ, by omega⟩, hp_not_pf⟩)) hpc
        · rintro ⟨hp_ne_ps, hp, hpa, -⟩
          have hpb : p ∣ astar / ps := by
            rw [← hbmul] at hpa
            rcases hp.dvd_mul.mp hpa with h1' | h2'
            · exact h1'
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hps_prime).mp h2') hp_ne_ps
          have hcond : p < ps ∨ p ∈ Q := by
            rcases hpf_a p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩) with hle | hpQ
            · exact Or.inl (by omega)
            · exact Or.inr hpQ
          exact ⟨⟨hp, dvd_mul_of_dvd_left hpb c, hbc0⟩, hcond⟩
      have hg_maps : (Z.sigma (fun astar ↦ phiSet ((n : ℚ) / (astar : ℚ) * (ps : ℚ)) (T1 astar ∪ T2 astar))).image g ⊆
          multiples n (Rsub.image (· / ps)) \ multiples n R_low := by
        intro m hm
        obtain ⟨⟨astar, c⟩, hac, rfl⟩ := Finset.mem_image.mp hm
        rw [Finset.mem_sigma] at hac
        dsimp only [g] at hac ⊢
        obtain ⟨hastar, hc⟩ := hac
        obtain ⟨h1, _, hsq, hpsa, _, ⟨g0, hg0R, hg0a⟩, hnotLow⟩ := hZ_props astar hastar
        obtain ⟨hc1, hc_le, _⟩ := mem_phiSet_iff.mp hc
        have hbmul : astar / ps * ps = astar := Nat.div_mul_cancel hpsa
        have hb1 : 1 ≤ astar / ps := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hbmul; omega
        have hdiv_eq : (n : ℚ) / (astar : ℚ) * (ps : ℚ) = (n : ℚ) / ((astar / ps : ℕ) : ℚ) := by
          have ha_cast : (astar : ℚ) = ((astar / ps : ℕ) : ℚ) * (ps : ℚ) := by exact_mod_cast hbmul.symm
          have hpsQ : (ps : ℚ) ≠ 0 := by exact_mod_cast hps_prime.ne_zero
          rw [ha_cast]; field_simp [hpsQ]
        have hbc_le : (astar / ps) * c ≤ n := by
          rw [hdiv_eq, floor_div_nat_eq (by positivity) hb1, Nat.floor_natCast, Nat.le_div_iff_mul_le hb1] at hc_le
          rwa [mul_comm] at hc_le
        have hbc_icc : (astar / ps) * c ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by nlinarith, hbc_le⟩
        rw [Finset.mem_sdiff]
        refine ⟨?_, ?_⟩
        · refine Finset.mem_filter.mpr ⟨hbc_icc, g0 / ps, Finset.mem_image_of_mem _ hg0R, ?_⟩
          have hg0_dvd_b : g0 / ps ∣ astar / ps := by
            have h1' : (g0 / ps) * ps = g0 := Nat.div_mul_cancel (hRs_dvd g0 (hRsub hg0R))
            obtain ⟨k, hk⟩ := hg0a
            refine ⟨k, Nat.eq_of_mul_eq_mul_right hps_prime.pos ?_⟩
            calc astar / ps * ps = astar := hbmul
              _ = g0 * k := hk
              _ = (g0 / ps * ps) * k := by rw [h1']
              _ = (g0 / ps * k) * ps := by ring
          exact dvd_mul_of_dvd_left hg0_dvd_b c
        · intro hlow
          obtain ⟨_, m0, hm0L, hm0_dvd⟩ := Finset.mem_filter.mp hlow
          have hm0P : m0 ∈ primitive A := (Finset.mem_filter.mp hm0L).1
          have hm0_sq := primitive_squarefree hQ hAopt hm0P
          have hm0_dvd_a : m0 ∣ astar := by
            rw [squarefree_dvd_iff_primeFactors_subset hm0_sq (by omega)]
            intro p hp
            have hp_in_bc : p ∈ ((astar / ps) * c).primeFactors :=
              Nat.primeFactors_mono hm0_dvd (by nlinarith) hp
            have hcond : p < ps ∨ p ∈ Q := by
              by_cases hpQ : p ∈ Q
              · exact Or.inr hpQ
              · left
                have hle : p ≤ maxPrimeOutside Q m0 := Finset.le_sup (f := id) (Finset.mem_sdiff.mpr ⟨hp, hpQ⟩)
                have hlt := (Finset.mem_filter.mp hm0L).2
                omega
            have hrec := hpf_recover astar hastar c hc
            have hmem' : p ∈ astar.primeFactors.erase ps :=
              hrec ▸ Finset.mem_filter.mpr ⟨hp_in_bc, hcond⟩
            exact Finset.mem_of_mem_erase hmem'
          exact hnotLow m0 hm0L hm0_dvd_a
      have hg_inj : Set.InjOn g
          ((Z.sigma (fun astar ↦ phiSet ((n : ℚ) / (astar : ℚ) * (ps : ℚ)) (T1 astar ∪ T2 astar))) :
            Set (Σ _ : ℕ, ℕ)) := by
        rintro ⟨a1, c1⟩ h1 ⟨a2, c2⟩ h2 hgeq
        rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
        dsimp only [g] at h1 h2 hgeq
        obtain ⟨ha1_pos, _, hsq1, hps1, _, _, _⟩ := hZ_props a1 h1.1
        obtain ⟨ha2_pos, _, hsq2, hps2, _, _, _⟩ := hZ_props a2 h2.1
        have hpf1 := hpf_recover a1 h1.1 c1 h1.2
        have hpf2 := hpf_recover a2 h2.1 c2 h2.2
        have herase_eq : a1.primeFactors.erase ps = a2.primeFactors.erase ps := by
          rw [← hpf1, hgeq, hpf2]
        have hpf_eq : a1.primeFactors = a2.primeFactors := by
          have hp1 : ps ∈ a1.primeFactors := Nat.mem_primeFactors.mpr ⟨hps_prime, hps1, by omega⟩
          have hp2 : ps ∈ a2.primeFactors := Nat.mem_primeFactors.mpr ⟨hps_prime, hps2, by omega⟩
          rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, herase_eq]
        have ha_eq : a1 = a2 := by
          have h1' := Nat.prod_primeFactors_of_squarefree hsq1
          have h2' := Nat.prod_primeFactors_of_squarefree hsq2
          rw [← h1', ← h2', hpf_eq]
        subst ha_eq
        have hb_pos : 0 < a1 / ps := Nat.pos_of_ne_zero fun h0 ↦ by
          have := Nat.div_mul_cancel hps1; rw [h0, zero_mul] at this; omega
        have hc_eq : c1 = c2 := Nat.eq_of_mul_eq_mul_left hb_pos hgeq
        subst hc_eq
        rfl
      calc ∑ astar ∈ Z, _ = (Z.sigma _).card := (Finset.card_sigma Z _).symm
        _ = ((Z.sigma _).image g).card := (Finset.card_image_of_injOn hg_inj).symm
        _ ≤ (multiples n (Rsub.image (· / ps)) \ multiples n R_low).card := Finset.card_le_card hg_maps
    -- Apply `theorem3_phiSet` term-by-term for every `a* ∈ Z`!
    calc 2 * Ksub.card
        ≤ 2 * ∑ astar ∈ Z, (phiSet ((n : ℚ) / (astar : ℚ)) (T1 astar ∪ T2 astar)).card :=
            Nat.mul_le_mul_left 2 hK_ub
      _ = ∑ astar ∈ Z, 2 * (phiSet ((n : ℚ) / (astar : ℚ)) (T1 astar ∪ T2 astar)).card :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ astar ∈ Z, (phiSet ((n : ℚ) / (astar : ℚ) * (ps : ℚ)) (T1 astar ∪ T2 astar)).card := by
            apply Finset.sum_le_sum
            intro astar hastar
            obtain ⟨ha1, _, hsq, hpsa, hpf_a, _, _⟩ := hZ_props astar hastar
            have hT1_pr : ∀ p ∈ T1 astar, p.Prime ∧ p < ps := fun p hp ↦ by
              have hf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
              exact ⟨hf.2, Finset.mem_range.mp hf.1⟩
            have hT2_pr : ∀ p ∈ T2 astar, p.Prime ∧ ps < p := fun p hp ↦ by
              have hf := Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1
              exact ⟨hQ p hf.1, hf.2⟩
            -- Verify `u = n / a* ≥ (∏ T2) / (∏ T3)` where `T3 = primes(≤ ps) \ T1`!
            have hu_lb : (∏ p ∈ T2 astar, (p : ℚ)) /
                (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1 astar), (p : ℚ)) ≤ (n : ℚ) / (astar : ℚ) := by
              set T3 := (Finset.Icc 1 ps).filter Nat.Prime \ T1 astar
              have hT3_eq : T3 = astar.primeFactors.filter (· ≤ ps) := by
                ext p
                simp only [T3, T1, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
                constructor
                · rintro ⟨⟨⟨_, hple⟩, hp⟩, hnot⟩
                  by_cases heq : p = ps
                  · subst heq; exact ⟨Nat.mem_primeFactors.mpr ⟨hps_prime, hpsa, by omega⟩, le_rfl⟩
                  · by_contra hnot_pf
                    exact hnot ⟨⟨by omega, hp⟩, fun h ↦ hnot_pf ⟨h, hple⟩⟩
                · rintro ⟨hp_pf, hple⟩
                  have hp := Nat.prime_of_mem_primeFactors hp_pf
                  exact ⟨⟨⟨hp.one_lt.le, hple⟩, hp⟩, fun h ↦ h.2 hp_pf⟩
              have ha_split : astar = (∏ p ∈ T3, p) * (∏ p ∈ astar.primeFactors.filter (ps < ·), p) := by
                rw [hT3_eq]
                nth_rw 1 [← Nat.prod_primeFactors_of_squarefree hsq]
                have := (Finset.prod_filter_mul_prod_filter_not astar.primeFactors (· ≤ ps) id).symm
                simpa [not_le] using this
              have hQ_sub : T2 astar ∪ astar.primeFactors.filter (ps < ·) ⊆ Q := by
                intro p hp
                rcases Finset.mem_union.mp hp with h1 | h2
                · exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).1
                · have hf := Finset.mem_filter.mp h2
                  rcases hpf_a p hf.1 with hle | hpQ
                  · omega
                  · exact hpQ
              have hQ_disj : Disjoint (T2 astar) (astar.primeFactors.filter (ps < ·)) := by
                rw [Finset.disjoint_left]
                intro p h1 h2
                exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_filter.mp h2).1
              have hprod_le_n : (∏ p ∈ T2 astar, p) * (∏ p ∈ astar.primeFactors.filter (ps < ·), p) ≤ n := by
                rw [← Finset.prod_union hQ_disj]
                exact le_trans (Finset.prod_le_prod_of_subset_of_one_le hQ_sub
                  fun p hp _ ↦ (hQ p hp).one_lt.le) hn
              have hcross : (∏ p ∈ T2 astar, p) * astar ≤ n * (∏ p ∈ T3, p) := by
                calc (∏ p ∈ T2 astar, p) * astar
                    = ((∏ p ∈ T2 astar, p) * (∏ p ∈ astar.primeFactors.filter (ps < ·), p)) *
                        (∏ p ∈ T3, p) := by
                          conv_lhs => rhs; rw [ha_split]
                          ring
                  _ ≤ n * (∏ p ∈ T3, p) := Nat.mul_le_mul_right _ hprod_le_n
              have hT3_pos : (0 : ℚ) < ∏ p ∈ T3, (p : ℚ) :=
                Finset.prod_pos fun p hp ↦ by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
              have ha_Qpos : (0 : ℚ) < (astar : ℚ) := by exact_mod_cast ha1
              rw [div_le_div_iff₀ hT3_pos ha_Qpos]
              have hcrossQ : (((∏ p ∈ T2 astar, p) * astar : ℕ) : ℚ) ≤ ((n * (∏ p ∈ T3, p) : ℕ) : ℚ) := by
                exact_mod_cast hcross
              simpa [Nat.cast_mul, Nat.cast_prod] using hcrossQ
            exact theorem3_phiSet hps_prime hps3 hT1_pr hT2_pr (by positivity) hu_lb
      _ ≤ (multiples n (Rsub.image (· / ps)) \ multiples n R_low).card := hG_lb
  -- Pick whichever of `K0`, `K1` is larger, get `|A_i| ≥ |A|` and `p^+(P(A_i), Q) < ps`!
  have hMlow_sub : multiples n R_low ⊆ A := by
    rw [← hAeq, hP_union, multiples_union]; exact Finset.subset_union_left
  have hA_card : A.card = (multiples n R_low).card + K.card := by
    have h := Finset.card_sdiff_add_card_eq_card hMlow_sub
    dsimp only [K]
    omega
  have finish_branch : ∀ (Rsub : Finset ℕ), Rsub ⊆ R_s →
      IsQAdmissible n Q (multiples n (R_low ∪ Rsub.image (· / ps))) →
      K.card ≤ (multiples n (Rsub.image (· / ps)) \ multiples n R_low).card → False := by
    intro Rsub hRsub hAdm hKge
    let Anew := multiples n (R_low ∪ Rsub.image (· / ps))
    have hAnew_card : A.card ≤ Anew.card := by
      have hunion : Anew = multiples n R_low ∪ (multiples n (Rsub.image (· / ps)) \ multiples n R_low) := by
        dsimp [Anew]; rw [multiples_union, Finset.union_sdiff_self_eq_union]
      have hdisj : Disjoint (multiples n R_low) (multiples n (Rsub.image (· / ps)) \ multiples n R_low) :=
        Finset.disjoint_sdiff
      rw [hunion, Finset.card_union_of_disjoint hdisj, hA_card]
      omega
    have hAnew_opt : IsQOptimal n Q Anew :=
      ⟨hAdm, le_antisymm (card_le_maxQCard hAdm) (hAopt.2 ▸ hAnew_card)⟩
    have hgen_pos : ∀ g ∈ R_low ∪ Rsub.image (· / ps), 1 ≤ g := by
      intro g hg
      rcases Finset.mem_union.mp hg with hL | hG
      · exact hApos g (primitive_subset A (Finset.mem_filter.mp hL).1)
      · exact (hG_props Rsub hRsub g hG).1
    have hPsub : primitive Anew ⊆ R_low ∪ Rsub.image (· / ps) := primitive_of_multiples_subset hgen_pos
    have hmax_lt : maxPrimeSetOutside Q (primitive Anew) < ps := by
      -- Every element of `primitive Anew` has `maxPrimeOutside Q < ps`
      have hlt_all : ∀ g ∈ primitive Anew, maxPrimeOutside Q g < ps := by
        intro g hg
        rcases Finset.mem_union.mp (hPsub hg) with hL | hG
        · exact (Finset.mem_filter.mp hL).2
        · exact (hG_props Rsub hRsub g hG).2.2.2
      by_cases h0 : maxPrimeSetOutside Q (primitive Anew) = 0
      · omega
      · obtain ⟨g, hg, hgeq⟩ := exists_mem_eq_maxPrimeSetOutside (by omega : 0 < maxPrimeSetOutside Q (primitive Anew))
        have := hlt_all g hg; omega
    have hmin := hmin_le Anew hAnew_opt
    omega
  by_cases h01 : K1.card ≤ K0.card
  · exact finish_branch R_s0 (Finset.filter_subset _ _) hA0_adm
      (le_trans (by omega : K.card ≤ 2 * K0.card) (h_double R_s0 K0 (Finset.filter_subset _ _) hK0_eq))
  · exact finish_branch R_s1 (Finset.filter_subset _ _) hA1_adm
      (le_trans (by omega : K.card ≤ 2 * K1.card) (h_double R_s1 K1 (Finset.filter_subset _ _) hK1_eq))

/-! ### Section 5, Part 2: Proof of Theorem 1 (`ahlswede_khachatrian_thm1`) -/

theorem ahlswede_khachatrian_thm1 {n : ℕ} {Q : Finset ℕ}
    (hQ : ∀ q ∈ Q, q.Prime) (hQ_ne : Q.Nonempty) (h2Q : 2 ∉ Q) (hn : ∏ q ∈ Q, q ≤ n) :
    ∃ q ∈ Q, maxQCard n Q = (akSet n Q q).card := by
  classical
  -- Step 1: `O_1(n, Q)` is nonempty by Part 1
  have hO1_ne : ∃ A, IsQOptimal n Q A ∧ maxPrimeSetOutside Q (primitive A) ≤ 2 :=
    exists_optimal_maxPrimeOutside_le_two hQ h2Q hn
  -- Step 2: Minimize `maxPrimeSet (primitive B)` over `O_1(n, Q)`
  let O1 : Finset (Finset ℕ) :=
    (Finset.Icc 1 n).powerset.filter fun B ↦ IsQOptimal n Q B ∧ maxPrimeSetOutside Q (primitive B) ≤ 2
  have hO1_fin_ne : O1.Nonempty := by
    obtain ⟨B, hBopt, hB2⟩ := hO1_ne
    exact ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hBopt.1.1, hBopt, hB2⟩⟩
  obtain ⟨B0, hB0_mem, hB0_min⟩ :=
    Finset.exists_min_image O1 (fun B ↦ maxPrimeSet (primitive B)) hO1_fin_ne
  set qt := maxPrimeSet (primitive B0)
  have hminQ : ∀ B : Finset ℕ, IsQOptimal n Q B → maxPrimeSetOutside Q (primitive B) ≤ 2 →
      qt ≤ maxPrimeSet (primitive B) := by
    intro B hB hB2
    exact hB0_min B (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hB.1.1, hB, hB2⟩)
  -- Pick `A ∈ O_2(n, Q) ∩ C(Q)` via Universal Lemma 1
  obtain ⟨A, hAopt, ⟨hA_out2, hA_qt_le⟩, hAcomp⟩ := exists_optimal_compressed_of_prop hQ
    (fun B ↦ maxPrimeSetOutside Q (primitive B) ≤ 2 ∧ maxPrimeSet (primitive B) ≤ qt)
    ⟨B0, (Finset.mem_filter.mp hB0_mem).2.1, (Finset.mem_filter.mp hB0_mem).2.2, le_rfl⟩
    (fun B p q hBopt ⟨hBout, hBqt⟩ hp hq hpq hallow ↦
      ⟨le_trans (leftPush_maxPrimeSetOutside_le hQ hp hq hpq hallow (by tauto) hBopt) hBout,
       le_trans (leftPush_maxPrimeSet_le hQ hp hq hpq hallow hBopt) hBqt⟩)
  have hAqt : maxPrimeSet (primitive A) = qt := le_antisymm hA_qt_le (hminQ A hAopt hA_out2)
  have hApos : ∀ a ∈ A, 0 < a := fun a ha ↦ (Finset.mem_Icc.mp (hAopt.1.1 ha)).1
  have hAeq : multiples n (primitive A) = A := multiples_primitive_eq hAopt
  -- Every prime factor of `b ∈ primitive A` lies in `insert 2 Q` (and is `≤ qt`)
  have hP_pf : ∀ b ∈ primitive A, ∀ p ∈ b.primeFactors, (p = 2 ∨ p ∈ Q) ∧ p ≤ qt := by
    intro b hb p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hple : p ≤ qt := by
      have h1 : p ≤ maxPrime b := Finset.le_sup (f := id) hp
      have h2 : maxPrime b ≤ maxPrimeSet (primitive A) := Finset.le_sup (f := maxPrime) hb
      omega
    refine ⟨?_, hple⟩
    by_cases hpQ : p ∈ Q
    · exact Or.inr hpQ
    · left
      have h1 : p ≤ maxPrimeOutside Q b := Finset.le_sup (f := id) (Finset.mem_sdiff.mpr ⟨hp, hpQ⟩)
      have h2 : maxPrimeOutside Q b ≤ maxPrimeSetOutside Q (primitive A) :=
        Finset.le_sup (f := maxPrimeOutside Q) hb
      have := hpp.two_le
      omega
  -- Show `A` is nonempty (because `∏ q ∈ Q, q ∈ akSet n Q q0`), hence `qt ∈ Q`!
  have hA_ne : A.Nonempty := by
    obtain ⟨q0, hq0⟩ := hQ_ne
    have hprod_in : (∏ q ∈ Q, q) ∈ akSet n Q q0 := by
      simp only [akSet, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨Finset.prod_pos fun p hp ↦ (hQ p hp).pos, hn⟩, Or.inl ?_⟩
      exact Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)
    have hpos : 0 < (akSet n Q q0).card := Finset.card_pos.mpr ⟨_, hprod_in⟩
    have hle : (akSet n Q q0).card ≤ A.card := hAopt.2 ▸ card_le_maxQCard (akSet_isQAdmissible hQ hq0)
    exact Finset.card_pos.mp (by omega)
  have hqt_in_Q : qt ∈ Q := by
    obtain ⟨a, haA⟩ := hA_ne
    obtain ⟨b, hbP, _⟩ := primitive_dvd_of_mem hApos haA
    obtain ⟨q0, hq0Q, hq0b⟩ := hAopt.1.2.2 b (primitive_subset A hbP)
    have hq0_gt2 : 2 < q0 := by
      have := (hQ q0 hq0Q).two_le
      have hne : q0 ≠ 2 := fun h ↦ h2Q (h ▸ hq0Q)
      omega
    have hq0_le : q0 ≤ qt := (hP_pf b hbP q0 (Nat.mem_primeFactors.mpr
      ⟨hQ q0 hq0Q, hq0b, (hApos b (primitive_subset A hbP)).ne'⟩)).2
    have hqt_gt2 : 2 < qt := by omega
    obtain ⟨c, hcP, hc_eq⟩ := exists_mem_eq_maxPrimeSet (by omega : 0 < maxPrimeSet (primitive A))
    rw [hAqt] at hc_eq
    have hc_gt1 : 1 < c := by
      obtain ⟨q1, hq1Q, hq1c⟩ := hAopt.1.2.2 c (primitive_subset A hcP)
      exact lt_of_lt_of_le (hQ q1 hq1Q).one_lt (Nat.le_of_dvd (hApos c (primitive_subset A hcP)) hq1c)
    have hqt_pf : qt ∈ c.primeFactors := by
      have h1 := maxPrime_pos_of_gt_one hc_gt1
      rw [hc_eq] at h1
      exact Nat.mem_primeFactors.mpr ⟨h1.1, h1.2.1, by omega⟩
    rcases (hP_pf c hcP qt hqt_pf).1 with h2 | hQ'
    · omega
    · exact hQ'
  have hqt_prime : qt.Prime := hQ qt hqt_in_Q
  let Q_le := Q.filter (· ≤ qt)
  let Q_lt := Q.filter (· < qt)
  -- Case 1: `Q_lt = ∅` (i.e. `qt = q_1`, `t = 1`)
  by_cases hQlt_empty : Q_lt = ∅
  · refine ⟨qt, hqt_in_Q, ?_⟩
    have hQle_eq : Q_le = {qt} := by
      ext q
      simp only [Q_le, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hqQ, hqle⟩
        by_contra hne
        have hmem : q ∈ Q_lt := Finset.mem_filter.mpr ⟨hqQ, by omega⟩
        rw [hQlt_empty] at hmem; simp at hmem
      · rintro rfl; exact ⟨hqt_in_Q, le_rfl⟩
    have hsub : A ⊆ akSet n Q qt := by
      intro m hmA
      obtain ⟨hm_icc, b, hbP, hbm⟩ := Finset.mem_filter.mp (hAeq.symm ▸ hmA)
      obtain ⟨q, hqQ, hqb⟩ := hAopt.1.2.2 b (primitive_subset A hbP)
      have hq_le : q ≤ qt := (hP_pf b hbP q (Nat.mem_primeFactors.mpr
        ⟨hQ q hqQ, hqb, (hApos b (primitive_subset A hbP)).ne'⟩)).2
      have hq_eq : q = qt := by
        have hmem : q ∈ Q_le := Finset.mem_filter.mpr ⟨hqQ, hq_le⟩
        rw [hQle_eq] at hmem; exact Finset.mem_singleton.mp hmem
      subst hq_eq
      simp only [akSet, Finset.mem_filter]
      refine ⟨hm_icc, Or.inl ?_⟩
      change (∏ p ∈ Q_le, p) ∣ m
      rw [hQle_eq, Finset.prod_singleton]
      exact dvd_trans hqb hbm
    have hle1 : maxQCard n Q ≤ (akSet n Q qt).card := hAopt.2 ▸ Finset.card_le_card hsub
    have hle2 : (akSet n Q qt).card ≤ maxQCard n Q := card_le_maxQCard (akSet_isQAdmissible hQ hqt_in_Q)
    exact le_antisymm hle1 hle2
  -- Case 2: `Q_lt.Nonempty` (`t > 1`), let `qprev = max(Q_lt)`
  have hQlt_ne : Q_lt.Nonempty := Finset.nonempty_iff_ne_empty.mpr hQlt_empty
  set qprev := Q_lt.max' hQlt_ne
  have hqp_mem : qprev ∈ Q_lt := Finset.max'_mem Q_lt hQlt_ne
  have hqp_in_Q : qprev ∈ Q := (Finset.mem_filter.mp hqp_mem).1
  have hqp_lt_qt : qprev < qt := (Finset.mem_filter.mp hqp_mem).2
  have hqp_prime : qprev.Prime := hQ qprev hqp_in_Q
  have hqp_gt2 : 2 < qprev := by
    have := hqp_prime.two_le; have hne : qprev ≠ 2 := fun h ↦ h2Q (h ▸ hqp_in_Q); omega
  have hqt_ge5 : 5 ≤ qt := by
    have : qprev ≠ 4 := fun h ↦ absurd hqp_prime (h ▸ by decide)
    have : qt ≠ 4 := fun h ↦ absurd hqt_prime (h ▸ by decide)
    omega
  -- First observe `qt ∉ A` (otherwise `qprev ∈ A` by `IsLeftCompressed`, contradicting `gcd qprev qt = 1`)
  have hqt_notA : qt ∉ A := by
    intro hqtA
    have hnot : ¬ qprev ∣ qt := fun h ↦
      (ne_of_lt hqp_lt_qt) ((Nat.prime_dvd_prime_iff_eq hqp_prime hqt_prime).mp h)
    have hsw := hAcomp qprev qt hqp_prime hqt_prime hqp_lt_qt (Or.inr ⟨hqp_in_Q, hqt_in_Q⟩)
      qt hqtA dvd_rfl hnot
    obtain ⟨hsw_eq, _⟩ := swapPQ_squarefree_eq hqp_prime hqt_prime (ne_of_lt hqp_lt_qt)
      hqt_prime.squarefree dvd_rfl hnot
    rw [hsw_eq, Nat.div_self hqt_prime.pos, one_mul] at hsw
    have hgt := hAopt.1.2.1 qprev hsw qt hqtA
    have hcop : Nat.gcd qprev qt = 1 :=
      hqp_prime.coprime_iff_not_dvd.mpr hnot
    omega
  -- Main claim of Part 2: `2 * qt ∈ A`!
  have h2qt_inA : 2 * qt ∈ A := by
    by_contra h2qt_notA
    -- Partition `P(A) = S_low ∪ S_t`
    let S_low := (primitive A).filter fun a ↦ maxPrime a < qt
    let S_t := (primitive A).filter fun a ↦ maxPrime a = qt
    have hP_union : primitive A = S_low ∪ S_t := by
      ext a
      simp only [S_low, S_t, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro ha
        have hle : maxPrime a ≤ qt := hAqt ▸ Finset.le_sup (f := maxPrime) ha
        by_cases heq : maxPrime a = qt
        · exact Or.inr ⟨ha, heq⟩
        · exact Or.inl ⟨ha, by omega⟩
      · rintro (⟨ha, _⟩ | ⟨ha, _⟩) <;> exact ha
    have hSt_dvd : ∀ b ∈ S_t, qt ∣ b := by
      intro b hb
      have hf := Finset.mem_filter.mp hb
      have hb_gt1 : 1 < b := by
        obtain ⟨q1, hq1Q, hq1b⟩ := hAopt.1.2.2 b (primitive_subset A hf.1)
        exact lt_of_lt_of_le (hQ q1 hq1Q).one_lt (Nat.le_of_dvd (hApos b (primitive_subset A hf.1)) hq1b)
      have := (maxPrime_pos_of_gt_one hb_gt1).2.1
      rwa [hf.2] at this
    have hSlow_not_dvd : ∀ b ∈ S_low, ¬ qt ∣ b := by
      intro b hb hqtb
      have hf := Finset.mem_filter.mp hb
      have hle : qt ≤ maxPrime b :=
        Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hqt_prime, hqtb, (hApos b (primitive_subset A hf.1)).ne'⟩)
      omega
    -- Because `qt ∉ A` and `2 * qt ∉ A`, every `b ∈ S_t` has a prime factor in `Q_lt`!
    have hSt_has_Qlt : ∀ b ∈ S_t, ∃ q ∈ Q_lt, q ∣ b / qt := by
      intro b hb
      have hbP : b ∈ primitive A := (Finset.mem_filter.mp hb).1
      have hb_sq := primitive_squarefree hQ hAopt hbP
      have hqtb := hSt_dvd b hb
      have hbmul : b / qt * qt = b := Nat.div_mul_cancel hqtb
      by_contra hnone
      push Not at hnone
      -- Every prime factor of `b` is in `{2, qt}`!
      have hb_pf_sub : b.primeFactors ⊆ {2, qt} := by
        intro p hp
        obtain ⟨h2Q', hple⟩ := hP_pf b hbP p hp
        rcases h2Q' with rfl | hpQ
        · simp
        · by_cases hpqt : p = qt
          · simp [hpqt]
          · exfalso
            have hp_in_Qlt : p ∈ Q_lt := Finset.mem_filter.mpr ⟨hpQ, by omega⟩
            have hpb := Nat.dvd_of_mem_primeFactors hp
            rw [← hbmul] at hpb
            rcases (hQ p hpQ).dvd_mul.mp hpb with h1 | h2
            · exact hnone p hp_in_Qlt h1
            · exact hpqt ((Nat.prime_dvd_prime_iff_eq (hQ p hpQ) hqt_prime).mp h2)
      have hqt_pf : qt ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hqt_prime, hqtb, hb_sq.ne_zero⟩
      have hb_eq : b = qt ∨ b = 2 * qt := by
        have hrad := Nat.prod_primeFactors_of_squarefree hb_sq
        by_cases h2b : 2 ∈ b.primeFactors
        · right
          have hset : b.primeFactors = {2, qt} := Finset.Subset.antisymm hb_pf_sub
            (fun p hp ↦ by rcases Finset.mem_insert.mp hp with rfl | h; exact h2b; rw [Finset.mem_singleton.mp h]; exact hqt_pf)
          rw [← hrad, hset, Finset.prod_pair (by omega)]
        · left
          have hset : b.primeFactors = {qt} := by
            ext p; constructor
            · intro hp
              rcases Finset.mem_insert.mp (hb_pf_sub hp) with rfl | h
              · exact absurd hp h2b
              · exact h
            · intro hp; rw [Finset.mem_singleton.mp hp]; exact hqt_pf
          rw [← hrad, hset, Finset.prod_singleton]
      rcases hb_eq with rfl | rfl
      · exact hqt_notA (primitive_subset A hbP)
      · exact h2qt_notA (primitive_subset A hbP)
    -- Split `S_t` and `K = A \ M(S_low)` by divisibility by `qprev`
    let S_t0 := S_t.filter (qprev ∣ ·)
    let S_t1 := S_t.filter (¬ qprev ∣ ·)
    let V_t0 := S_t0.image (· / qt)
    let V_t1 := S_t1.image (· / qt)
    let K := A \ multiples n S_low
    let K0 := K.filter (qprev ∣ ·)
    let K1 := K.filter (¬ qprev ∣ ·)
    have hK_split : K.card = K0.card + K1.card :=
      (Finset.card_filter_add_card_filter_not (s := K) (p := (qprev ∣ ·))).symm
    -- Analog of Lemma 5(1)-(2)
    have hK0_eq : K0 ⊆ multiples n S_t0 \ multiples n S_low := by
      intro a ha
      have haK := (Finset.mem_filter.mp ha).1
      have hqpa : qprev ∣ a := (Finset.mem_filter.mp ha).2
      have haA : a ∈ A := (Finset.mem_sdiff.mp haK).1
      have ha_notLow : a ∉ multiples n S_low := (Finset.mem_sdiff.mp haK).2
      rw [Finset.mem_sdiff]
      refine ⟨?_, ha_notLow⟩
      obtain ⟨ha_icc, b, hbP, hba⟩ := Finset.mem_filter.mp (hAeq.symm ▸ haA)
      have hbSt : b ∈ S_t := by
        rcases Finset.mem_union.mp (hP_union ▸ hbP) with hlow | hst
        · exact absurd (Finset.mem_filter.mpr ⟨ha_icc, b, hlow, hba⟩) ha_notLow
        · exact hst
      have hqpb : qprev ∣ b := by
        by_contra hqpb_not
        have hb_sq := primitive_squarefree hQ hAopt hbP
        have hqtb := hSt_dvd b hbSt
        obtain ⟨hswap_eq, hb_qeq⟩ := swapPQ_squarefree_eq hqp_prime hqt_prime (ne_of_lt hqp_lt_qt) hb_sq hqtb hqpb_not
        have hswap_in : swapPQ qprev qt b ∈ A :=
          hAcomp qprev qt hqp_prime hqt_prime hqp_lt_qt (Or.inr ⟨hqp_in_Q, hqt_in_Q⟩)
            b (primitive_subset A hbP) hqtb hqpb_not
        have hswap_dvd_a : swapPQ qprev qt b ∣ a := by
          rw [hswap_eq]
          have h1 : b / qt ∣ a := dvd_trans (Nat.div_dvd_of_dvd hqtb) hba
          have hcop : Nat.Coprime (b / qt) qprev :=
            (hqp_prime.coprime_iff_not_dvd.mpr fun h ↦ hqpb_not (hb_qeq ▸ dvd_mul_of_dvd_left h qt)).symm
          exact hcop.mul_dvd_of_dvd_of_dvd h1 hqpa
        obtain ⟨m, hmP, hmswap⟩ := primitive_dvd_of_mem hApos hswap_in
        have hm_not_qt : ¬ qt ∣ m := fun hqtm ↦
          swapPQ_not_dvd_q hqp_prime hqt_prime (ne_of_lt hqp_lt_qt) hb_sq.ne_zero hqtb hqpb_not (dvd_trans hqtm hmswap)
        have hm_low : m ∈ S_low := by
          rcases Finset.mem_union.mp (hP_union ▸ hmP) with hlow | hst
          · exact hlow
          · exact absurd (hSt_dvd m hst) hm_not_qt
        exact ha_notLow (Finset.mem_filter.mpr ⟨ha_icc, m, hm_low, dvd_trans hmswap hswap_dvd_a⟩)
      exact Finset.mem_filter.mpr ⟨ha_icc, b, Finset.mem_filter.mpr ⟨hbSt, hqpb⟩, hba⟩
    have hK1_eq : K1 ⊆ multiples n S_t1 \ multiples n S_low := by
      intro a ha
      have haK := (Finset.mem_filter.mp ha).1
      have hqpa_not : ¬ qprev ∣ a := (Finset.mem_filter.mp ha).2
      have haA : a ∈ A := (Finset.mem_sdiff.mp haK).1
      have ha_notLow : a ∉ multiples n S_low := (Finset.mem_sdiff.mp haK).2
      rw [Finset.mem_sdiff]
      refine ⟨?_, ha_notLow⟩
      obtain ⟨ha_icc, b, hbP, hba⟩ := Finset.mem_filter.mp (hAeq.symm ▸ haA)
      have hbSt : b ∈ S_t := by
        rcases Finset.mem_union.mp (hP_union ▸ hbP) with hlow | hst
        · exact absurd (Finset.mem_filter.mpr ⟨ha_icc, b, hlow, hba⟩) ha_notLow
        · exact hst
      have hqpb_not : ¬ qprev ∣ b := fun hqpb ↦ hqpa_not (dvd_trans hqpb hba)
      exact Finset.mem_filter.mpr ⟨ha_icc, b, Finset.mem_filter.mpr ⟨hbSt, hqpb_not⟩, hba⟩
    -- Properties of `Vsub = Ssub.image (· / qt)`
    have hV_props : ∀ (Ssub : Finset ℕ), Ssub ⊆ S_t →
        ∀ m ∈ Ssub.image (· / qt),
          1 ≤ m ∧ m * qt ∈ Ssub ∧ (∃ q ∈ Q, q ∣ m) ∧ maxPrime m < qt ∧ maxPrimeOutside Q m ≤ 2 := by
      intro Ssub hSsub m hm
      obtain ⟨b, hbS, rfl⟩ := Finset.mem_image.mp hm
      have hbSt : b ∈ S_t := hSsub hbS
      have hbP : b ∈ primitive A := (Finset.mem_filter.mp hbSt).1
      have hb_sq := primitive_squarefree hQ hAopt hbP
      have hqtb := hSt_dvd b hbSt
      have hmul : b / qt * qt = b := Nat.div_mul_cancel hqtb
      obtain ⟨q, hqQlt, hqm⟩ := hSt_has_Qlt b hbSt
      have hqQ : q ∈ Q := (Finset.mem_filter.mp hqQlt).1
      have hm1 : 1 ≤ b / qt := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hmul; exact hb_sq.ne_zero hmul.symm
      have hnot_qt : ¬ qt ∣ b / qt := fun h ↦
        (Nat.squarefree_iff_prime_squarefree.mp hb_sq) qt hqt_prime (hmul ▸ mul_dvd_mul_right h qt)
      have hmax_lt : maxPrime (b / qt) < qt := by
        by_cases h1 : b / qt ≤ 1
        · have : maxPrime (b / qt) = 0 := by
            have h1eq : b / qt = 1 := by omega
            simp [maxPrime, h1eq]
          omega
        · obtain ⟨hrp, hrd, _⟩ := maxPrime_pos_of_gt_one (by omega : 1 < b / qt)
          have hr_pf_b : maxPrime (b / qt) ∈ b.primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrd (Nat.div_dvd_of_dvd hqtb), hb_sq.ne_zero⟩
          have hr_le : maxPrime (b / qt) ≤ qt := (hP_pf b hbP _ hr_pf_b).2
          have hr_ne : maxPrime (b / qt) ≠ qt := by intro h; rw [h] at hrd; exact hnot_qt hrd
          omega
      have hout_le : maxPrimeOutside Q (b / qt) ≤ 2 := by
        apply Finset.sup_le
        intro p hp
        have hppf := (Finset.mem_sdiff.mp hp).1
        have hp_notQ := (Finset.mem_sdiff.mp hp).2
        have hpb : p ∈ b.primeFactors := Nat.primeFactors_mono (Nat.div_dvd_of_dvd hqtb) hb_sq.ne_zero hppf
        rcases (hP_pf b hbP p hpb).1 with rfl | hpQ
        · exact le_rfl
        · exact absurd hpQ hp_notQ
      exact ⟨hm1, hmul.symm ▸ hbS, ⟨q, hqQ, hqm⟩, hmax_lt, hout_le⟩
    have hcross_gcd : ∀ (Ssub : Finset ℕ), Ssub ⊆ S_t →
        ∀ c ∈ S_low, ∀ m ∈ Ssub.image (· / qt), 1 < Nat.gcd c m := by
      intro Ssub hSsub c hc m hm
      obtain ⟨_, hmq_in, _, _, _⟩ := hV_props Ssub hSsub m hm
      have hcP : c ∈ primitive A := (Finset.mem_filter.mp hc).1
      have hmqP : m * qt ∈ primitive A := (Finset.mem_filter.mp (hSsub hmq_in)).1
      have hgt : 1 < Nat.gcd c (m * qt) := hAopt.1.2.1 c (primitive_subset A hcP) (m * qt) (primitive_subset A hmqP)
      have hcop : Nat.Coprime c qt := (hqt_prime.coprime_iff_not_dvd.mpr (hSlow_not_dvd c hc)).symm
      rw [Nat.gcd_comm, hcop.symm.gcd_mul_right_cancel m, Nat.gcd_comm] at hgt
      exact hgt
    have hA0_adm : IsQAdmissible n Q (multiples n (S_low ∪ V_t0)) := by
      apply multiples_isQAdmissible_of_gen
      · intro x hx y hy
        rcases Finset.mem_union.mp hx with hxL | hxV <;> rcases Finset.mem_union.mp hy with hyL | hyV
        · exact hAopt.1.2.1 x (primitive_subset A (Finset.mem_filter.mp hxL).1)
            y (primitive_subset A (Finset.mem_filter.mp hyL).1)
        · exact hcross_gcd S_t0 (Finset.filter_subset _ _) x hxL y hyV
        · rw [Nat.gcd_comm]; exact hcross_gcd S_t0 (Finset.filter_subset _ _) y hyL x hxV
        · obtain ⟨hx1, hxmq, _, _, _⟩ := hV_props S_t0 (Finset.filter_subset _ _) x hxV
          obtain ⟨_, hymq, _, _, _⟩ := hV_props S_t0 (Finset.filter_subset _ _) y hyV
          have hqpx : qprev ∣ x := by
            rcases hqp_prime.dvd_mul.mp (Finset.mem_filter.mp hxmq).2 with h1 | h2
            · exact h1
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp_prime hqt_prime).mp h2) (ne_of_lt hqp_lt_qt)
          have hqpy : qprev ∣ y := by
            rcases hqp_prime.dvd_mul.mp (Finset.mem_filter.mp hymq).2 with h1 | h2
            · exact h1
            · exact absurd ((Nat.prime_dvd_prime_iff_eq hqp_prime hqt_prime).mp h2) (ne_of_lt hqp_lt_qt)
          exact lt_of_lt_of_le hqp_prime.one_lt
            (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx1) (Nat.dvd_gcd hqpx hqpy))
      · intro x hx
        rcases Finset.mem_union.mp hx with hxL | hxV
        · exact hAopt.1.2.2 x (primitive_subset A (Finset.mem_filter.mp hxL).1)
        · exact (hV_props S_t0 (Finset.filter_subset _ _) x hxV).2.2.1
    have hA1_adm : IsQAdmissible n Q (multiples n (S_low ∪ V_t1)) := by
      apply multiples_isQAdmissible_of_gen
      · intro x hx y hy
        rcases Finset.mem_union.mp hx with hxL | hxV <;> rcases Finset.mem_union.mp hy with hyL | hyV
        · exact hAopt.1.2.1 x (primitive_subset A (Finset.mem_filter.mp hxL).1)
            y (primitive_subset A (Finset.mem_filter.mp hyL).1)
        · exact hcross_gcd S_t1 (Finset.filter_subset _ _) x hxL y hyV
        · rw [Nat.gcd_comm]; exact hcross_gcd S_t1 (Finset.filter_subset _ _) y hyL x hxV
        · obtain ⟨_, hxmq, _, _, _⟩ := hV_props S_t1 (Finset.filter_subset _ _) x hxV
          obtain ⟨_, hymq, _, _, _⟩ := hV_props S_t1 (Finset.filter_subset _ _) y hyV
          have hxP : x * qt ∈ primitive A := (Finset.mem_filter.mp (Finset.mem_filter.mp hxmq).1).1
          have hyP : y * qt ∈ primitive A := (Finset.mem_filter.mp (Finset.mem_filter.mp hymq).1).1
          have hqpx_not : ¬ qprev ∣ x * qt := (Finset.mem_filter.mp hxmq).2
          have hqpy_not : ¬ qprev ∣ y * qt := (Finset.mem_filter.mp hymq).2
          have hx_sq := primitive_squarefree hQ hAopt hxP
          have hqt_x : qt ∣ x * qt := dvd_mul_left qt x
          obtain ⟨hswap_eq, _⟩ := swapPQ_squarefree_eq hqp_prime hqt_prime (ne_of_lt hqp_lt_qt) hx_sq hqt_x hqpx_not
          have hqpx_in : x * qprev ∈ A := by
            have h1 := hAcomp qprev qt hqp_prime hqt_prime hqp_lt_qt (Or.inr ⟨hqp_in_Q, hqt_in_Q⟩)
              (x * qt) (primitive_subset A hxP) hqt_x hqpx_not
            rwa [hswap_eq, Nat.mul_div_cancel x hqt_prime.pos] at h1
          have hgt : 1 < Nat.gcd (x * qprev) (y * qt) :=
            hAopt.1.2.1 (x * qprev) hqpx_in (y * qt) (primitive_subset A hyP)
          have hcop1 : Nat.Coprime qprev (y * qt) := hqp_prime.coprime_iff_not_dvd.mpr hqpy_not
          have hqt_not_x : ¬ qt ∣ x := fun h ↦
            (Nat.squarefree_iff_prime_squarefree.mp hx_sq) qt hqt_prime (mul_dvd_mul_right h qt)
          have hcop2 : Nat.Coprime x qt := (hqt_prime.coprime_iff_not_dvd.mpr hqt_not_x).symm
          rw [hcop1.gcd_mul_right_cancel x, Nat.gcd_comm, hcop2.symm.gcd_mul_right_cancel y, Nat.gcd_comm] at hgt
          exact hgt
      · intro x hx
        rcases Finset.mem_union.mp hx with hxL | hxV
        · exact hAopt.1.2.2 x (primitive_subset A (Finset.mem_filter.mp hxL).1)
        · exact (hV_props S_t1 (Finset.filter_subset _ _) x hxV).2.2.1
    -- Doubling step using `two_mul_phiSet_le_empty` (only `T2 = ∅`!)
    have h_double : ∀ (Ssub Ksub : Finset ℕ), Ssub ⊆ S_t →
        Ksub ⊆ multiples n Ssub \ multiples n S_low →
        2 * Ksub.card ≤ (multiples n (Ssub.image (· / qt)) \ multiples n S_low).card := by
      intro Ssub Ksub hSsub hKsub
      let W0 : Finset ℕ := insert 2 Q_le
      let sig : ℕ → ℕ := fun a ↦ ∏ p ∈ a.primeFactors.filter (· ∈ W0), p
      let Z := Ksub.image sig
      let T1 : ℕ → Finset ℕ := fun astar ↦ W0 \ astar.primeFactors
      have hZ_props : ∀ astar ∈ Z,
          1 ≤ astar ∧ astar ≤ n ∧ Squarefree astar ∧ qt ∣ astar ∧
          (∀ p ∈ astar.primeFactors, p ∈ W0) ∧
          (∃ g ∈ Ssub, g ∣ astar) ∧
          (∀ m ∈ S_low, ¬ m ∣ astar) := by
        intro astar hastar
        obtain ⟨a, haK, rfl⟩ := Finset.mem_image.mp hastar
        have haM := (Finset.mem_sdiff.mp (hKsub haK)).1
        have ha_notLow := (Finset.mem_sdiff.mp (hKsub haK)).2
        obtain ⟨ha_icc, g, hgS, hga⟩ := Finset.mem_filter.mp haM
        have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha_icc).1; omega
        have hsig_dvd : sig a ∣ a :=
          dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (rad_dvd a)
        have hsig_pos : 0 < sig a :=
          Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos
        have hsig_sq : Squarefree (sig a) := (rad_squarefree a).squarefree_of_dvd
          (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _))
        have hsig_pf : (sig a).primeFactors = a.primeFactors.filter (· ∈ W0) := by
          ext p
          simp only [Nat.mem_primeFactors, Finset.mem_filter, ne_eq]
          constructor
          · rintro ⟨hp, hpd, -⟩
            obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hpd
            have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
            rw [(Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq]
            exact ⟨Nat.mem_primeFactors.mp (Finset.mem_filter.mp hq).1, (Finset.mem_filter.mp hq).2⟩
          · rintro ⟨⟨hp, hpa, -⟩, hpW⟩
            refine ⟨hp, Finset.dvd_prod_of_mem id (Finset.mem_filter.mpr
              ⟨Nat.mem_primeFactors.mpr ⟨hp, hpa, ha0⟩, hpW⟩), hsig_pos.ne'⟩
        have hgP : g ∈ primitive A := (Finset.mem_filter.mp (hSsub hgS)).1
        have hg_sq := primitive_squarefree hQ hAopt hgP
        have hg_dvd_sig : g ∣ sig a := by
          rw [squarefree_dvd_iff_primeFactors_subset hg_sq hsig_pos.ne', hsig_pf]
          intro p hp
          refine Finset.mem_filter.mpr ⟨Nat.primeFactors_mono hga ha0 hp, ?_⟩
          obtain ⟨h2Q', hple⟩ := hP_pf g hgP p hp
          rcases h2Q' with rfl | hpQ
          · exact Finset.mem_insert_self 2 _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpQ, hple⟩)
        refine ⟨hsig_pos, le_trans (Nat.le_of_dvd (Finset.mem_Icc.mp ha_icc).1 hsig_dvd)
          (Finset.mem_Icc.mp ha_icc).2, hsig_sq, dvd_trans (hSt_dvd g (hSsub hgS)) hg_dvd_sig, ?_,
          ⟨g, hgS, hg_dvd_sig⟩, ?_⟩
        · intro p hp; rw [hsig_pf] at hp; exact (Finset.mem_filter.mp hp).2
        · intro m hmL hmsig
          exact ha_notLow (Finset.mem_filter.mpr ⟨ha_icc, m, hmL, dvd_trans hmsig hsig_dvd⟩)
      have hK_ub : Ksub.card ≤ ∑ astar ∈ Z, (phiSet ((n : ℚ) / (astar : ℚ)) (T1 astar)).card := by
        let f : ℕ → Σ _ : ℕ, ℕ := fun a ↦ ⟨sig a, a / sig a⟩
        have hf_maps : Ksub.image f ⊆ Z.sigma (fun astar ↦ phiSet ((n : ℚ) / (astar : ℚ)) (T1 astar)) := by
          intro x hx
          obtain ⟨a, haK, rfl⟩ := Finset.mem_image.mp hx
          have ha_icc : a ∈ Finset.Icc 1 n := (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hKsub haK)).1).1
          have ha0 : a ≠ 0 := by have := (Finset.mem_Icc.mp ha_icc).1; omega
          have hsig_in : sig a ∈ Z := Finset.mem_image_of_mem sig haK
          obtain ⟨hsig1, _, _, _, _, _, _⟩ := hZ_props (sig a) hsig_in
          have hsig_dvd : sig a ∣ a :=
            dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (rad_dvd a)
          have hmul : sig a * (a / sig a) = a := Nat.mul_div_cancel' hsig_dvd
          have hc1 : 1 ≤ a / sig a := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hmul; exact ha0 hmul.symm
          have hc_le : a / sig a ≤ ⌊(n : ℚ) / (sig a : ℚ)⌋₊ := by
            rw [floor_div_nat_eq (by positivity) hsig1, Nat.floor_natCast, Nat.le_div_iff_mul_le hsig1]
            rw [mul_comm, hmul]; exact (Finset.mem_Icc.mp ha_icc).2
          rw [Finset.mem_sigma]
          refine ⟨hsig_in, mem_phiSet_iff.mpr ⟨hc1, hc_le, fun p hp hpc ↦ ?_⟩⟩
          have hpW : p ∈ W0 := (Finset.mem_sdiff.mp hp).1
          have hp_not := (Finset.mem_sdiff.mp hp).2
          have hpp : p.Prime := by
            rcases Finset.mem_insert.mp hpW with rfl | hq'
            · exact Nat.prime_two
            · exact hQ p (Finset.mem_filter.mp hq').1
          have hpa : p ∣ a := dvd_trans hpc (Nat.div_dvd_of_dvd hsig_dvd)
          have hp_in_sig : p ∈ (sig a).primeFactors :=
            Nat.mem_primeFactors.mpr ⟨hpp, Finset.dvd_prod_of_mem id
              (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpp, hpa, ha0⟩, hpW⟩), by omega⟩
          exact hp_not hp_in_sig
        have hf_inj : Set.InjOn f (Ksub : Set ℕ) := by
          intro a1 _ a2 _ hfeq
          have hd1 : sig a1 ∣ a1 :=
            dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (rad_dvd a1)
          have hd2 : sig a2 ∣ a2 :=
            dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) (rad_dvd a2)
          have hfst : sig a1 = sig a2 := congrArg Sigma.fst hfeq
          have hsnd : a1 / sig a1 = a2 / sig a2 := by simpa [f] using congrArg Sigma.snd hfeq
          calc a1 = sig a1 * (a1 / sig a1) := (Nat.mul_div_cancel' hd1).symm
            _ = sig a2 * (a2 / sig a2) := by rw [hsnd, hfst]
            _ = a2 := Nat.mul_div_cancel' hd2
        calc Ksub.card = (Ksub.image f).card := (Finset.card_image_of_injOn hf_inj).symm
          _ ≤ (Z.sigma _).card := Finset.card_le_card hf_maps
          _ = ∑ astar ∈ Z, _ := Finset.card_sigma Z _
      have hV_lb : ∑ astar ∈ Z, (phiSet ((n : ℚ) / (astar : ℚ) * (qt : ℚ)) (T1 astar)).card ≤
          (multiples n (Ssub.image (· / qt)) \ multiples n S_low).card := by
        let g : (Σ _ : ℕ, ℕ) → ℕ := fun x ↦ (x.1 / qt) * x.2
        have hpf_recover : ∀ astar ∈ Z, ∀ c ∈ phiSet ((n : ℚ) / (astar : ℚ) * (qt : ℚ)) (T1 astar),
            ((astar / qt) * c).primeFactors.filter (fun p ↦ p ∈ W0 ∧ p ≠ qt) = astar.primeFactors.erase qt := by
          intro astar hastar c hc
          obtain ⟨h1, _, hsq, hqta, hpf_a, _, _⟩ := hZ_props astar hastar
          obtain ⟨hc1, _, hcT⟩ := mem_phiSet_iff.mp hc
          have hbmul : astar / qt * qt = astar := Nat.div_mul_cancel hqta
          have hb0 : astar / qt ≠ 0 := fun h0 ↦ by rw [h0, zero_mul] at hbmul; omega
          have hbc0 : (astar / qt) * c ≠ 0 := mul_ne_zero hb0 (by omega)
          ext p
          simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_primeFactors, ne_eq]
          constructor
          · rintro ⟨⟨hp, hpbc, -⟩, ⟨hpW, hpne⟩⟩
            refine ⟨hpne, hp, ?_, by omega⟩
            rcases hp.dvd_mul.mp hpbc with hpb | hpc
            · exact dvd_trans hpb (Nat.div_dvd_of_dvd hqta)
            · by_contra hpa_not
              exact hcT p (Finset.mem_sdiff.mpr ⟨hpW, fun h ↦ hpa_not (Nat.dvd_of_mem_primeFactors h)⟩) hpc
          · rintro ⟨hpne, hp, hpa, -⟩
            have hpb : p ∣ astar / qt := by
              rw [← hbmul] at hpa
              rcases hp.dvd_mul.mp hpa with h1' | h2'
              · exact h1'
              · exact absurd ((Nat.prime_dvd_prime_iff_eq hp hqt_prime).mp h2') hpne
            have hpW : p ∈ W0 := hpf_a p (Nat.mem_primeFactors.mpr ⟨hp, hpa, by omega⟩)
            exact ⟨⟨hp, dvd_mul_of_dvd_left hpb c, hbc0⟩, hpW, hpne⟩
        have hg_maps : (Z.sigma (fun astar ↦ phiSet ((n : ℚ) / (astar : ℚ) * (qt : ℚ)) (T1 astar))).image g ⊆
            multiples n (Ssub.image (· / qt)) \ multiples n S_low := by
          intro m hm
          obtain ⟨⟨astar, c⟩, hac, rfl⟩ := Finset.mem_image.mp hm
          rw [Finset.mem_sigma] at hac
          dsimp only [g] at hac ⊢
          obtain ⟨hastar, hc⟩ := hac
          obtain ⟨h1, _, _, hqta, _, ⟨g0, hg0S, hg0a⟩, hnotLow⟩ := hZ_props astar hastar
          obtain ⟨hc1, hc_le, _⟩ := mem_phiSet_iff.mp hc
          have hbmul : astar / qt * qt = astar := Nat.div_mul_cancel hqta
          have hb1 : 1 ≤ astar / qt := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hbmul; omega
          have hdiv_eq : (n : ℚ) / (astar : ℚ) * (qt : ℚ) = (n : ℚ) / ((astar / qt : ℕ) : ℚ) := by
            have ha_cast : (astar : ℚ) = ((astar / qt : ℕ) : ℚ) * (qt : ℚ) := by exact_mod_cast hbmul.symm
            have hqtQ : (qt : ℚ) ≠ 0 := by exact_mod_cast hqt_prime.ne_zero
            rw [ha_cast]; field_simp [hqtQ]
          have hbc_le : (astar / qt) * c ≤ n := by
            rw [hdiv_eq, floor_div_nat_eq (by positivity) hb1, Nat.floor_natCast, Nat.le_div_iff_mul_le hb1] at hc_le
            rwa [mul_comm] at hc_le
          have hbc_icc : (astar / qt) * c ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by nlinarith, hbc_le⟩
          rw [Finset.mem_sdiff]
          refine ⟨?_, ?_⟩
          · refine Finset.mem_filter.mpr ⟨hbc_icc, g0 / qt, Finset.mem_image_of_mem _ hg0S, ?_⟩
            have hg0_dvd_b : g0 / qt ∣ astar / qt := by
              have h1' : (g0 / qt) * qt = g0 := Nat.div_mul_cancel (hSt_dvd g0 (hSsub hg0S))
              obtain ⟨k, hk⟩ := hg0a
              refine ⟨k, Nat.eq_of_mul_eq_mul_right hqt_prime.pos ?_⟩
              calc astar / qt * qt = astar := hbmul
                _ = g0 * k := hk
                _ = (g0 / qt * qt) * k := by rw [h1']
                _ = (g0 / qt * k) * qt := by ring
            exact dvd_mul_of_dvd_left hg0_dvd_b c
          · intro hlow
            obtain ⟨_, m0, hm0L, hm0_dvd⟩ := Finset.mem_filter.mp hlow
            have hm0P : m0 ∈ primitive A := (Finset.mem_filter.mp hm0L).1
            have hm0_sq := primitive_squarefree hQ hAopt hm0P
            have hm0_dvd_a : m0 ∣ astar := by
              rw [squarefree_dvd_iff_primeFactors_subset hm0_sq (by omega)]
              intro p hp
              have hp_in_bc : p ∈ ((astar / qt) * c).primeFactors :=
                Nat.primeFactors_mono hm0_dvd (by nlinarith) hp
              obtain ⟨h2Q', hple⟩ := hP_pf m0 hm0P p hp
              have hpW : p ∈ W0 := by
                rcases h2Q' with rfl | hpQ
                · exact Finset.mem_insert_self 2 _
                · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hpQ, hple⟩)
              have hpne : p ≠ qt := by
                have hle : p ≤ maxPrime m0 := Finset.le_sup (f := id) hp
                have hlt := (Finset.mem_filter.mp hm0L).2
                omega
              have hrec := hpf_recover astar hastar c hc
              have hmem : p ∈ (astar / qt * c).primeFactors.filter (fun p ↦ p ∈ W0 ∧ p ≠ qt) :=
                Finset.mem_filter.mpr ⟨hp_in_bc, hpW, hpne⟩
              rw [hrec] at hmem
              exact Finset.mem_of_mem_erase hmem
            exact hnotLow m0 hm0L hm0_dvd_a
        have hg_inj : Set.InjOn g
            ((Z.sigma (fun astar ↦ phiSet ((n : ℚ) / (astar : ℚ) * (qt : ℚ)) (T1 astar))) :
              Set (Σ _ : ℕ, ℕ)) := by
          rintro ⟨a1, c1⟩ h1 ⟨a2, c2⟩ h2 hgeq
          rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
          dsimp only [g] at h1 h2 hgeq
          obtain ⟨ha1_pos, _, hsq1, hqt1, _, _, _⟩ := hZ_props a1 h1.1
          obtain ⟨ha2_pos, _, hsq2, hqt2, _, _, _⟩ := hZ_props a2 h2.1
          have herase_eq : a1.primeFactors.erase qt = a2.primeFactors.erase qt := by
            rw [← hpf_recover a1 h1.1 c1 h1.2, hgeq, hpf_recover a2 h2.1 c2 h2.2]
          have hpf_eq : a1.primeFactors = a2.primeFactors := by
            have hp1 : qt ∈ a1.primeFactors := Nat.mem_primeFactors.mpr ⟨hqt_prime, hqt1, by omega⟩
            have hp2 : qt ∈ a2.primeFactors := Nat.mem_primeFactors.mpr ⟨hqt_prime, hqt2, by omega⟩
            rw [← Finset.insert_erase hp1, ← Finset.insert_erase hp2, herase_eq]
          have ha_eq : a1 = a2 := by
            rw [← Nat.prod_primeFactors_of_squarefree hsq1, ← Nat.prod_primeFactors_of_squarefree hsq2, hpf_eq]
          subst ha_eq
          have hb_pos : 0 < a1 / qt := Nat.pos_of_ne_zero fun h0 ↦ by
            have := Nat.div_mul_cancel hqt1; rw [h0, zero_mul] at this; omega
          have hc_eq : c1 = c2 := Nat.eq_of_mul_eq_mul_left hb_pos hgeq
          subst hc_eq
          rfl
        calc ∑ astar ∈ Z, _ = (Z.sigma _).card := (Finset.card_sigma Z _).symm
          _ = ((Z.sigma _).image g).card := (Finset.card_image_of_injOn hg_inj).symm
          _ ≤ (multiples n (Ssub.image (· / qt)) \ multiples n S_low).card := Finset.card_le_card hg_maps
      calc 2 * Ksub.card
          ≤ 2 * ∑ astar ∈ Z, (phiSet ((n : ℚ) / (astar : ℚ)) (T1 astar)).card := Nat.mul_le_mul_left 2 hK_ub
        _ = ∑ astar ∈ Z, 2 * (phiSet ((n : ℚ) / (astar : ℚ)) (T1 astar)).card := Finset.mul_sum _ _ _
        _ ≤ ∑ astar ∈ Z, (phiSet ((n : ℚ) / (astar : ℚ) * (qt : ℚ)) (T1 astar)).card := by
              apply Finset.sum_le_sum
              intro astar hastar
              obtain ⟨ha1, _, _, hqta, _, _, _⟩ := hZ_props astar hastar
              have hT1_pr : ∀ p ∈ T1 astar, p.Prime ∧ p < qt := by
                intro p hp
                have hpW := (Finset.mem_sdiff.mp hp).1
                have hp_not := (Finset.mem_sdiff.mp hp).2
                have hpne : p ≠ qt := fun h ↦ hp_not (h ▸ Nat.mem_primeFactors.mpr ⟨hqt_prime, hqta, by omega⟩)
                rcases Finset.mem_insert.mp hpW with rfl | hq'
                · exact ⟨Nat.prime_two, by omega⟩
                · have hf := Finset.mem_filter.mp hq'
                  exact ⟨hQ p hf.1, by omega⟩
              exact two_mul_phiSet_le_empty hqt_prime (by omega) hT1_pr (by positivity)
        _ ≤ (multiples n (Ssub.image (· / qt)) \ multiples n S_low).card := hV_lb
    have hMlow_sub : multiples n S_low ⊆ A := by
      rw [← hAeq, hP_union, multiples_union]; exact Finset.subset_union_left
    have hA_card : A.card = (multiples n S_low).card + K.card := by
      have h := Finset.card_sdiff_add_card_eq_card hMlow_sub
      dsimp only [K]
      omega
    have finish_branch : ∀ (Ssub : Finset ℕ), Ssub ⊆ S_t →
        IsQAdmissible n Q (multiples n (S_low ∪ Ssub.image (· / qt))) →
        K.card ≤ (multiples n (Ssub.image (· / qt)) \ multiples n S_low).card → False := by
      intro Ssub hSsub hAdm hKge
      let Anew := multiples n (S_low ∪ Ssub.image (· / qt))
      have hAnew_card : A.card ≤ Anew.card := by
        have hunion : Anew = multiples n S_low ∪ (multiples n (Ssub.image (· / qt)) \ multiples n S_low) := by
          dsimp [Anew]; rw [multiples_union, Finset.union_sdiff_self_eq_union]
        have hdisj : Disjoint (multiples n S_low) (multiples n (Ssub.image (· / qt)) \ multiples n S_low) :=
          Finset.disjoint_sdiff
        rw [hunion, Finset.card_union_of_disjoint hdisj, hA_card]
        omega
      have hAnew_opt : IsQOptimal n Q Anew :=
        ⟨hAdm, le_antisymm (card_le_maxQCard hAdm) (hAopt.2 ▸ hAnew_card)⟩
      have hgen_pos : ∀ g ∈ S_low ∪ Ssub.image (· / qt), 1 ≤ g := by
        intro g hg
        rcases Finset.mem_union.mp hg with hL | hV
        · exact hApos g (primitive_subset A (Finset.mem_filter.mp hL).1)
        · exact (hV_props Ssub hSsub g hV).1
      have hPsub : primitive Anew ⊆ S_low ∪ Ssub.image (· / qt) := primitive_of_multiples_subset hgen_pos
      have hout_le : maxPrimeSetOutside Q (primitive Anew) ≤ 2 := by
        apply Finset.sup_le
        intro g hg
        rcases Finset.mem_union.mp (hPsub hg) with hL | hV
        · exact le_trans (Finset.le_sup (f := maxPrimeOutside Q) (Finset.mem_filter.mp hL).1) hA_out2
        · exact (hV_props Ssub hSsub g hV).2.2.2.2
      have hmax_lt : maxPrimeSet (primitive Anew) < qt := by
        by_cases h0 : maxPrimeSet (primitive Anew) = 0
        · omega
        · obtain ⟨g, hg, hgeq⟩ := exists_mem_eq_maxPrimeSet (by omega : 0 < maxPrimeSet (primitive Anew))
          rcases Finset.mem_union.mp (hPsub hg) with hL | hV
          · have := (Finset.mem_filter.mp hL).2; omega
          · have := (hV_props Ssub hSsub g hV).2.2.2.1; omega
      have hmin := hminQ Anew hAnew_opt hout_le
      omega
    by_cases h01 : K1.card ≤ K0.card
    · exact finish_branch S_t0 (Finset.filter_subset _ _) hA0_adm
        (le_trans (by omega : K.card ≤ 2 * K0.card) (h_double S_t0 K0 (Finset.filter_subset _ _) hK0_eq))
    · exact finish_branch S_t1 (Finset.filter_subset _ _) hA1_adm
        (le_trans (by omega : K.card ≤ 2 * K1.card) (h_double S_t1 K1 (Finset.filter_subset _ _) hK1_eq))
  -- Now `2 * qt ∈ A`, so by `IsLeftCompressed Q A`, `2 * q ∈ A` for ALL `q ∈ Q_le`!
  have h2q_inA : ∀ q ∈ Q_le, 2 * q ∈ A := by
    intro q hq
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    have hqle : q ≤ qt := (Finset.mem_filter.mp hq).2
    by_cases heq : q = qt
    · exact heq ▸ h2qt_inA
    · have hqlt : q < qt := by omega
      have hqp := hQ q hqQ
      have hq_not_2qt : ¬ q ∣ 2 * qt := by
        intro hd
        rcases hqp.dvd_mul.mp hd with h1 | h2
        · have : q = 2 := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp h1
          exact h2Q (this ▸ hqQ)
        · exact heq ((Nat.prime_dvd_prime_iff_eq hqp hqt_prime).mp h2)
      have hsq2qt : Squarefree (2 * qt) := by
        rw [Nat.squarefree_mul_iff]
        exact ⟨Nat.prime_two.coprime_iff_not_dvd.mpr (fun h ↦
          by have : 2 = qt := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hqt_prime).mp h; omega),
          Nat.prime_two.squarefree, hqt_prime.squarefree⟩
      have hqt_dvd : qt ∣ 2 * qt := dvd_mul_left qt 2
      have hsw := hAcomp q qt hqp hqt_prime hqlt (Or.inr ⟨hqQ, hqt_in_Q⟩) (2 * qt) h2qt_inA hqt_dvd hq_not_2qt
      obtain ⟨hsw_eq, _⟩ := swapPQ_squarefree_eq hqp hqt_prime heq hsq2qt hqt_dvd hq_not_2qt
      rwa [hsw_eq, Nat.mul_div_cancel 2 hqt_prime.pos] at hsw
  -- Finally, every `a ∈ A` lies in `akSet n Q qt`!
  refine ⟨qt, hqt_in_Q, ?_⟩
  have hsub : A ⊆ akSet n Q qt := by
    intro m hmA
    obtain ⟨hm_icc, b, hbP, hbm⟩ := Finset.mem_filter.mp (hAeq.symm ▸ hmA)
    simp only [akSet, Finset.mem_filter]
    refine ⟨hm_icc, ?_⟩
    by_cases h2b : 2 ∣ b
    · right
      obtain ⟨q, hqQ, hqb⟩ := hAopt.1.2.2 b (primitive_subset A hbP)
      have hqle : q ≤ qt := (hP_pf b hbP q (Nat.mem_primeFactors.mpr
        ⟨hQ q hqQ, hqb, (hApos b (primitive_subset A hbP)).ne'⟩)).2
      have hcop : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr fun h ↦
        h2Q ((Nat.prime_dvd_prime_iff_eq Nat.prime_two (hQ q hqQ)).mp h ▸ hqQ)
      exact ⟨q, ⟨hqQ, hqle⟩, dvd_trans (hcop.mul_dvd_of_dvd_of_dvd h2b hqb) hbm⟩
    · left
      have hprod_dvd_b : (∏ p ∈ Q_le, p) ∣ b := by
        rw [prod_dvd_iff_forall_dvd (fun p hp ↦ hQ p (Finset.mem_filter.mp hp).1)]
        intro q hq
        have hgt := hAopt.1.2.1 b (primitive_subset A hbP) (2 * q) (h2q_inA q hq)
        have hcop2 : Nat.Coprime b 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2b).symm
        rw [mul_comm 2 q, Nat.gcd_comm, hcop2.symm.gcd_mul_right_cancel q, Nat.gcd_comm] at hgt
        have hqp := hQ q (Finset.mem_filter.mp hq).1
        by_contra hqb_not
        have hcopq : Nat.Coprime b q := (hqp.coprime_iff_not_dvd.mpr hqb_not).symm
        rw [Nat.Coprime] at hcopq
        omega
      exact dvd_trans hprod_dvd_b hbm
  exact le_antisymm (hAopt.2 ▸ Finset.card_le_card hsub)
    (card_le_maxQCard (akSet_isQAdmissible hQ hqt_in_Q))

/-! ### Main Theorem: Erdős Problem #534 (`JSP-000428`) -/

theorem erdos_534 (N : ℕ) (hN : 2 ≤ N) :
    ∃ q ∈ N.primeFactors, IsAdmissible N (ahlswedeKhachatrian N q) ∧
      maxCard N = (ahlswedeKhachatrian N q).card := by
  by_cases h2 : 2 ∣ N
  · exact erdos_534_even hN h2
  · have hN0 : N ≠ 0 := by omega
    have hQ : ∀ q ∈ N.primeFactors, q.Prime := fun _ hq ↦ Nat.prime_of_mem_primeFactors hq
    have hQ_ne : N.primeFactors.Nonempty := by
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : N ≠ 1)
      exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpd, hN0⟩⟩
    have h2Q : 2 ∉ N.primeFactors := fun h ↦ h2 (Nat.dvd_of_mem_primeFactors h)
    have hn : ∏ q ∈ N.primeFactors, q ≤ N := rad_le hN0
    obtain ⟨q, hq, hcard⟩ := ahlswede_khachatrian_thm1 hQ hQ_ne h2Q hn
    have hak_eq : akSet N N.primeFactors q = ahlswedeKhachatrian N q := rfl
    rw [hak_eq] at hcard
    refine ⟨q, hq, ahlswedeKhachatrian_isAdmissible hq, ?_⟩
    exact le_antisymm (hcard ▸ maxCard_le_maxQCard hN)
      (card_le_maxCard (ahlswedeKhachatrian_isAdmissible hq))

/-- Direct extremal formulation without `sSup`: for every `N ≥ 2`, one of the
Ahlswede-Khachatrian families `ahlswedeKhachatrian N q` (`q ∈ N.primeFactors`)
is admissible and achieves at least the cardinality of every admissible subset
of `{1, ..., N}`. -/
theorem erdos_534_explicit (N : ℕ) (hN : 2 ≤ N) :
    ∃ q ∈ N.primeFactors,
      IsAdmissible N (ahlswedeKhachatrian N q) ∧
      ∀ A : Finset ℕ, IsAdmissible N A → A.card ≤ (ahlswedeKhachatrian N q).card := by
  obtain ⟨q, hq, hadm, hmax⟩ := erdos_534 N hN
  exact ⟨q, hq, hadm, fun A hA ↦ hmax ▸ card_le_maxCard hA⟩

end JSP000428
