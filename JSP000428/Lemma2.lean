import JSP000428.Defs
import JSP000428.PrimeBounds

open Finset

namespace JSP000428

/-! ### Helper lemmas for `phiSet`, `⌊u⌋₊`, and prime factorizations -/

lemma floor_div_nat_eq {u : ℚ} (hu : 0 ≤ u) {d : ℕ} (hd : 0 < d) :
    ⌊u / (d : ℚ)⌋₊ = ⌊u⌋₊ / d := by
  have hdQ : (0 : ℚ) < d := by exact_mod_cast hd
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hd, ← Nat.cast_le (α := ℚ), Nat.cast_mul]
    have h1 : (⌊u / (d : ℚ)⌋₊ : ℚ) ≤ u / (d : ℚ) := Nat.floor_le (div_nonneg hu hdQ.le)
    have h2 : (⌊u / (d : ℚ)⌋₊ : ℚ) * d ≤ u := (le_div_iff₀ hdQ).mp h1
    have h3 : (⌊u / (d : ℚ)⌋₊ * d : ℕ) ≤ ⌊u⌋₊ := Nat.le_floor (by exact_mod_cast h2)
    exact_mod_cast h3
  · apply Nat.le_floor
    rw [le_div_iff₀ hdQ]
    have h1 : (⌊u⌋₊ / d * d : ℕ) ≤ ⌊u⌋₊ := Nat.div_mul_le_self ⌊u⌋₊ d
    have h2 : ((⌊u⌋₊ / d : ℕ) : ℚ) * d ≤ (⌊u⌋₊ : ℚ) := by exact_mod_cast h1
    exact le_trans h2 (Nat.floor_le hu)

lemma floor_eq_floor_mul_div {u : ℚ} (hu : 0 ≤ u) {d : ℕ} (hd : 0 < d) :
    ⌊u⌋₊ = ⌊u * (d : ℚ)⌋₊ / d := by
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have h1 := floor_div_nat_eq (u := u * d) (mul_nonneg hu (by positivity)) hd
  rw [mul_div_cancel_right₀ u hdQ] at h1
  exact h1

lemma phiSet_mono {u v : ℚ} (huv : u ≤ v) (T : Finset ℕ) : phiSet u T ⊆ phiSet v T := by
  intro x hx
  simp only [phiSet, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, le_trans hx.1.2 (Nat.floor_mono huv)⟩, hx.2⟩

lemma mem_phiSet_iff {u : ℚ} {T : Finset ℕ} {x : ℕ} :
    x ∈ phiSet u T ↔ 1 ≤ x ∧ x ≤ ⌊u⌋₊ ∧ ∀ p ∈ T, ¬ p ∣ x := by
  simp [phiSet, and_assoc]

lemma primeFactors_dvd_small_large (ps m : ℕ) :
    let a := ∏ p ∈ m.primeFactors.filter (· < ps), p ^ m.factorization p
    m ≠ 0 → a ∣ m ∧ 0 < a ∧ (∀ p ∈ a.primeFactors, p < ps) ∧
      (∀ p ∈ (m / a).primeFactors, ps ≤ p) := by
  intro a hm0
  have ha_pos : 0 < a :=
    Finset.prod_pos fun p hp ↦ pow_pos (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).pos _
  have ha_dvd : a ∣ m := by
    have hfull : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m :=
      Nat.prod_factorization_pow_eq_self hm0
    rw [← hfull]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
  have ha_pf : ∀ p ∈ a.primeFactors, p < ps := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hpd
    have hqp := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    have hlt := (Finset.mem_filter.mp hq).2
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hpr hqp).mp (hpr.dvd_of_dvd_pow hpq)
    rwa [heq]
  have hd_pf : ∀ p ∈ (m / a).primeFactors, ps ≤ p := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    by_contra hlt
    push Not at hlt
    have hpm : p ∣ m := dvd_trans hpd (Nat.div_dvd_of_dvd ha_dvd)
    have hpmem : p ∈ m.primeFactors.filter (· < ps) :=
      Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hpr, hpm, hm0⟩, hlt⟩
    have hpk_a : p ^ m.factorization p ∣ a := Finset.dvd_prod_of_mem _ hpmem
    have hpk1_m : p ^ (m.factorization p + 1) ∣ m := by
      have h1 : p ^ m.factorization p * p ∣ a * (m / a) := mul_dvd_mul hpk_a hpd
      rw [Nat.mul_div_cancel' ha_dvd] at h1
      rwa [pow_succ]
    have hle := (hpr.pow_dvd_iff_le_factorization hm0).mp hpk1_m
    omega
  exact ⟨ha_dvd, ha_pos, ha_pf, hd_pf⟩

lemma smallPart_mul_unique {ps a1 d1 a2 d2 : ℕ}
    (ha1 : 0 < a1) (hd1 : 0 < d1) (ha2 : 0 < a2) (hd2 : 0 < d2)
    (h1a : ∀ p ∈ a1.primeFactors, p < ps) (h1d : ∀ p ∈ d1.primeFactors, ps ≤ p)
    (h2a : ∀ p ∈ a2.primeFactors, p < ps) (h2d : ∀ p ∈ d2.primeFactors, ps ≤ p)
    (heq : a1 * d1 = a2 * d2) : a1 = a2 ∧ d1 = d2 := by
  have hcop12 : Nat.Coprime a1 d2 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h1 := h1a p (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd (Nat.gcd_dvd_left _ _), ha1.ne'⟩)
    have h2 := h2d p (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd (Nat.gcd_dvd_right _ _), hd2.ne'⟩)
    omega
  have hcop21 : Nat.Coprime a2 d1 := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have h1 := h2a p (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd (Nat.gcd_dvd_left _ _), ha2.ne'⟩)
    have h2 := h1d p (Nat.mem_primeFactors.mpr ⟨hp, dvd_trans hpd (Nat.gcd_dvd_right _ _), hd1.ne'⟩)
    omega
  have h1 : a1 ∣ a2 := hcop12.dvd_of_dvd_mul_right (heq ▸ dvd_mul_right a1 d1)
  have h2 : a2 ∣ a1 := hcop21.dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right a2 d2)
  have ha : a1 = a2 := Nat.dvd_antisymm h1 h2
  subst ha
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left ha1 heq⟩

lemma maxPrime_pos_of_gt_one {m : ℕ} (hm : 1 < m) :
    (maxPrime m).Prime ∧ maxPrime m ∣ m ∧ ∀ p ∈ m.primeFactors, p ≤ maxPrime m := by
  obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
  have hne : m.primeFactors.Nonempty := ⟨q, Nat.mem_primeFactors.mpr ⟨hq, hqm, by omega⟩⟩
  have hmem : maxPrime m ∈ m.primeFactors := by
    obtain ⟨p, hp, hpeq⟩ := Finset.exists_mem_eq_sup m.primeFactors hne id
    change m.primeFactors.sup id ∈ m.primeFactors
    rwa [hpeq]
  exact ⟨Nat.prime_of_mem_primeFactors hmem, Nat.dvd_of_mem_primeFactors hmem,
    fun p hp ↦ Finset.le_sup (f := id) hp⟩

lemma maxPrime_mul_prime_of_gt {b p : ℕ} (hb : 0 < b) (hp : p.Prime)
    (hgt : maxPrime b < p) : maxPrime (b * p) = p := by
  have hbp0 : b * p ≠ 0 := mul_ne_zero hb.ne' hp.ne_zero
  apply le_antisymm
  · apply Finset.sup_le
    intro r hr
    change r ≤ p
    have hpr := Nat.prime_of_mem_primeFactors hr
    have hrd := Nat.dvd_of_mem_primeFactors hr
    rcases hpr.dvd_mul.mp hrd with hrb | hrp
    · have hrb_mem : r ∈ b.primeFactors := Nat.mem_primeFactors.mpr ⟨hpr, hrb, hb.ne'⟩
      have hle : r ≤ maxPrime b := Finset.le_sup (f := id) hrb_mem
      omega
    · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hrp)
  · exact Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_left p b, hbp0⟩)

/-! ### Lemma 2 (Ahlswede-Khachatrian 1996, Section 3) -/

/-- Step 2 of Lemma 2: when `T* = primes(< ps) ∪ T2` forbids all primes `< ps`. -/
lemma lemma2_core {ps : ℕ} (hps : ps.Prime) (hps3 : 3 ≤ ps)
    {T2 : Finset ℕ} (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    (hpi : ∀ q : ℕ, q.Prime → ps ≤ q →
      2 * Nat.primeCounting q - Nat.primeCounting ps + 1 + T2.card ≤ Nat.primeCounting (q * ps))
    (v : ℚ) (hv : 0 ≤ v) :
    let Tstar := (Finset.range ps).filter Nat.Prime ∪ T2
    (phiSet v Tstar).card ≤ ((phiSet (v * ps) Tstar) \ (phiSet v Tstar)).card := by
  intro Tstar
  have hps_pos : 0 < ps := hps.pos
  have hps_not_Tstar : ps ∉ Tstar := by
    intro hmem
    rcases Finset.mem_union.mp hmem with h1 | h2
    · exact lt_irrefl ps (Finset.mem_range.mp (Finset.mem_filter.mp h1).1)
    · exact lt_irrefl ps (hT2 ps h2).2
  by_cases hv1 : v < 1
  · have hfl : ⌊v⌋₊ = 0 := Nat.floor_eq_zero.mpr hv1
    have hempty : phiSet v Tstar = ∅ := by
      ext x; simp [phiSet, hfl]
    simp [hempty]
  push Not at hv1
  by_cases hvps : v < (ps : ℚ)
  · have hcard_le : (phiSet v Tstar).card ≤ 1 := by
      have hsub : phiSet v Tstar ⊆ {1} := by
        intro x hx
        obtain ⟨hx1, hxfl, hxT⟩ := mem_phiSet_iff.mp hx
        simp only [Finset.mem_singleton]
        by_contra hxne1
        obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hxne1
        have hp_lt : p < ps := by
          have hxlt : (x : ℚ) < ps := lt_of_le_of_lt (le_trans (by exact_mod_cast hxfl) (Nat.floor_le hv)) hvps
          have hxn : x < ps := by exact_mod_cast hxlt
          exact lt_of_le_of_lt (Nat.le_of_dvd (by omega) hpx) hxn
        have hp_in : p ∈ Tstar :=
          Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hp_lt, hp⟩)
        exact hxT p hp_in hpx
      exact le_trans (Finset.card_le_card hsub) (by simp)
    have hps_mem : ps ∈ phiSet (v * ps) Tstar \ phiSet v Tstar := by
      rw [Finset.mem_sdiff, mem_phiSet_iff, mem_phiSet_iff]
      refine ⟨⟨by omega, Nat.le_floor (by nlinarith), ?_⟩, ?_⟩
      · intro p hp hpd
        have hpp : p.Prime := by
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exact (hT2 p h2).1
        have heq : p = ps := (Nat.prime_dvd_prime_iff_eq hpp hps).mp hpd
        exact hps_not_Tstar (heq ▸ hp)
      · rintro ⟨_, hle, _⟩
        have h1 : (ps : ℚ) ≤ v := le_trans (by exact_mod_cast hle) (Nat.floor_le hv)
        linarith
    exact le_trans hcard_le (Finset.card_pos.mpr ⟨ps, hps_mem⟩)
  push Not at hvps
  set N := ⌊v⌋₊
  set M := ⌊v * (ps : ℚ)⌋₊
  have hN_ge_ps : ps ≤ N := Nat.le_floor (by exact_mod_cast hvps)
  have hN_pos : 0 < N := by omega
  have hM_ge : N * ps ≤ M := by
    apply Nat.le_floor
    have h1 : (N : ℚ) ≤ v := Nat.floor_le hv
    push_cast; nlinarith
  let F : Finset ℕ := insert 1 ((phiSet v Tstar).filter fun b ↦ b ≠ 1 ∧ b * maxPrime b ≤ N)
  let τ : ℕ → Finset ℕ := fun b ↦
    (Finset.Icc (max ps (maxPrime b)) (N / b)).filter fun p ↦ p.Prime ∧ p ∉ T2
  let τ₁ : ℕ → Finset ℕ := fun b ↦
    (Finset.Ioc (N / b) (M / b)).filter fun p ↦ p.Prime ∧ p ∉ T2
  have hF_props : ∀ b ∈ F, b ∈ phiSet v Tstar ∧ 1 ≤ b ∧ b * maxPrime b ≤ N := by
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb'
    · refine ⟨mem_phiSet_iff.mpr ⟨le_rfl, by omega, fun p hp h1 ↦ ?_⟩, le_rfl, ?_⟩
      · have hpp : p.Prime := by
          rcases Finset.mem_union.mp hp with h1' | h2'
          · exact (Finset.mem_filter.mp h1').2
          · exact (hT2 p h2').1
        exact hpp.not_dvd_one h1
      · simp [maxPrime]
    · have hf := Finset.mem_filter.mp hb'
      exact ⟨hf.1, (mem_phiSet_iff.mp hf.1).1, hf.2.2⟩
  have h_upper : (phiSet v Tstar).card ≤ 1 + ∑ b ∈ F, (τ b).card := by
    have h1_mem : 1 ∈ phiSet v Tstar := (hF_props 1 (Finset.mem_insert_self 1 _)).1
    have herase : (phiSet v Tstar).card = 1 + ((phiSet v Tstar).erase 1).card := by
      have := Finset.card_erase_add_one h1_mem; omega
    rw [herase]
    refine Nat.add_le_add_left ?_ 1
    let f : ℕ → Σ _ : ℕ, ℕ := fun m ↦ ⟨m / maxPrime m, maxPrime m⟩
    have hf_maps : ((phiSet v Tstar).erase 1).image f ⊆ F.sigma τ := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      have hm_ne1 : m ≠ 1 := (Finset.mem_erase.mp hm).1
      have hm_phi : m ∈ phiSet v Tstar := (Finset.mem_erase.mp hm).2
      obtain ⟨hm1, hmN, hmT⟩ := mem_phiSet_iff.mp hm_phi
      obtain ⟨hp_prime, hpm, hp_max⟩ := maxPrime_pos_of_gt_one (by omega : 1 < m)
      set p := maxPrime m
      set b := m / p
      have hbp : b * p = m := Nat.div_mul_cancel hpm
      have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_mul] at hbp; omega
      have hp_ge_ps : ps ≤ p := by
        by_contra hlt
        push Not at hlt
        exact hmT p (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp_prime⟩)) hpm
      have hp_not_T2 : p ∉ T2 := fun hpT2 ↦ hmT p (Finset.mem_union_right _ hpT2) hpm
      have hmaxb_le_p : maxPrime b ≤ p := by
        apply Finset.sup_le
        intro r hr
        have hrb : r ∣ b := Nat.dvd_of_mem_primeFactors hr
        have hrp := Nat.prime_of_mem_primeFactors hr
        exact hp_max r (Nat.mem_primeFactors.mpr ⟨hrp, dvd_trans hrb (Nat.div_dvd_of_dvd hpm), by omega⟩)
      have hb_in_F : b ∈ F := by
        by_cases hb1 : b = 1
        · rw [hb1]; exact Finset.mem_insert_self 1 _
        · apply Finset.mem_insert_of_mem
          refine Finset.mem_filter.mpr ⟨?_, hb1, ?_⟩
          · rw [mem_phiSet_iff]
            exact ⟨hb_pos, le_trans (Nat.div_le_self m p) hmN,
              fun q hq hqb ↦ hmT q hq (dvd_trans hqb (Nat.div_dvd_of_dvd hpm))⟩
          · calc b * maxPrime b ≤ b * p := Nat.mul_le_mul_left b hmaxb_le_p
              _ = m := hbp
              _ ≤ N := hmN
      rw [Finset.mem_sigma]
      refine ⟨hb_in_F, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨max_le hp_ge_ps hmaxb_le_p, ?_⟩,
        hp_prime, hp_not_T2⟩⟩
      exact (Nat.le_div_iff_mul_le hb_pos).mpr (by rw [mul_comm, hbp]; exact hmN)
    have hf_inj : Set.InjOn f (((phiSet v Tstar).erase 1) : Set ℕ) := by
      intro m1 hm1 m2 hm2 hfeq
      have h1 : 1 < m1 := by
        have hne := (Finset.mem_erase.mp hm1).1
        have hge := (mem_phiSet_iff.mp (Finset.mem_erase.mp hm1).2).1; omega
      have h2 : 1 < m2 := by
        have hne := (Finset.mem_erase.mp hm2).1
        have hge := (mem_phiSet_iff.mp (Finset.mem_erase.mp hm2).2).1; omega
      have hp1 := (maxPrime_pos_of_gt_one h1).2.1
      have hp2 := (maxPrime_pos_of_gt_one h2).2.1
      have hfst : m1 / maxPrime m1 = m2 / maxPrime m2 := congrArg Sigma.fst hfeq
      have hsnd : maxPrime m1 = maxPrime m2 := by
        have h := congrArg Sigma.snd hfeq
        simpa [f] using h
      calc m1 = (m1 / maxPrime m1) * maxPrime m1 := (Nat.div_mul_cancel hp1).symm
        _ = (m2 / maxPrime m2) * maxPrime m2 := by rw [hfst, hsnd]
        _ = m2 := Nat.div_mul_cancel hp2
    calc ((phiSet v Tstar).erase 1).card
        = (((phiSet v Tstar).erase 1).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (F.sigma τ).card := Finset.card_le_card hf_maps
      _ = ∑ b ∈ F, (τ b).card := Finset.card_sigma F τ
  have h_lower : 1 + ∑ b ∈ F, (τ₁ b).card ≤ ((phiSet (v * ps) Tstar) \ (phiSet v Tstar)).card := by
    let g : (Σ _ : ℕ, ℕ) → ℕ := fun x ↦ x.1 * x.2
    set k := Nat.log ps N + 1
    have hpsk_gt : N < ps ^ k := Nat.lt_pow_succ_log_self hps.one_lt N
    have hpsk_le : ps ^ k ≤ M := by
      have h1 : ps ^ Nat.log ps N ≤ N := Nat.pow_log_le_self ps hN_pos.ne'
      calc ps ^ k = ps ^ Nat.log ps N * ps := pow_succ ps (Nat.log ps N)
        _ ≤ N * ps := Nat.mul_le_mul_right ps h1
        _ ≤ M := hM_ge
    have hpsk_in : ps ^ k ∈ phiSet (v * ps) Tstar \ phiSet v Tstar := by
      rw [Finset.mem_sdiff, mem_phiSet_iff, mem_phiSet_iff]
      refine ⟨⟨Nat.one_le_pow k ps hps_pos, hpsk_le, ?_⟩, ?_⟩
      · intro p hp hpd
        have hpp : p.Prime := by
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exact (hT2 p h2).1
        have heq : p = ps := (Nat.prime_dvd_prime_iff_eq hpp hps).mp (hpp.dvd_of_dvd_pow hpd)
        exact hps_not_Tstar (heq ▸ hp)
      · rintro ⟨_, hle, _⟩; omega
    have hg_maps : (F.sigma τ₁).image g ⊆ (phiSet (v * ps) Tstar \ phiSet v Tstar).erase (ps ^ k) := by
      intro m hm
      obtain ⟨⟨b, p⟩, hbp, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_sigma] at hbp
      dsimp only at hbp
      obtain ⟨hbF, hp_tau⟩ := hbp
      obtain ⟨hb_phi, hb1, hbmax⟩ := hF_props b hbF
      obtain ⟨_, _, hbT⟩ := mem_phiSet_iff.mp hb_phi
      have hpf := Finset.mem_filter.mp hp_tau
      have hpioc := Finset.mem_Ioc.mp hpf.1
      have hp_prime : p.Prime := hpf.2.1
      have hp_not_T2 : p ∉ T2 := hpf.2.2
      have hbp_gt_N : N < b * p := by
        have h1 : N / b < p := hpioc.1
        have := Nat.div_add_mod N b
        have := Nat.mod_lt N hb1
        nlinarith
      have hbp_le_M : b * p ≤ M := by
        have h1 : p ≤ M / b := hpioc.2
        have := Nat.div_mul_le_self M b
        nlinarith
      have hmaxb_lt_p : maxPrime b < p := by
        have h1 : maxPrime b ≤ N / b := (Nat.le_div_iff_mul_le hb1).mpr (by rw [mul_comm]; exact hbmax)
        have h2 : N / b < p := hpioc.1
        omega
      have hp_ge_ps : ps ≤ p := by
        by_cases hb_eq1 : b = 1
        · subst hb_eq1; simp at hpioc; omega
        · obtain ⟨hq_pr, hqb, _⟩ := maxPrime_pos_of_gt_one (by omega : 1 < b)
          have hq_ge : ps ≤ maxPrime b := by
            by_contra hqlt
            push Not at hqlt
            exact hbT (maxPrime b) (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hqlt, hq_pr⟩)) hqb
          omega
      have hbp_ne_psk : b * p ≠ ps ^ k := by
        intro heq
        have hp_dvd : p ∣ ps ^ k := heq ▸ dvd_mul_left p b
        have hp_eq : p = ps := (Nat.prime_dvd_prime_iff_eq hp_prime hps).mp (hp_prime.dvd_of_dvd_pow hp_dvd)
        subst hp_eq
        by_cases hb_eq1 : b = 1
        · subst hb_eq1
          rw [one_mul] at heq
          have : p ≤ N := hN_ge_ps
          omega
        · have hb_dvd : b ∣ p ^ k := heq ▸ dvd_mul_right b p
          obtain ⟨q, hq, hqb⟩ := Nat.exists_prime_and_dvd hb_eq1
          have hq_eq : q = p := (Nat.prime_dvd_prime_iff_eq hq hps).mp
            (hq.dvd_of_dvd_pow (dvd_trans hqb hb_dvd))
          subst hq_eq
          have hle : q ≤ maxPrime b :=
            Finset.le_sup (f := id) (Nat.mem_primeFactors.mpr ⟨hq, hqb, by omega⟩)
          omega
      rw [Finset.mem_erase, Finset.mem_sdiff, mem_phiSet_iff, mem_phiSet_iff]
      dsimp only [g]
      refine ⟨hbp_ne_psk, ⟨⟨by nlinarith [hp_prime.two_le], hbp_le_M, ?_⟩, ?_⟩⟩
      · intro q hq hqbp
        have hqp : q.Prime := by
          rcases Finset.mem_union.mp hq with h1 | h2
          · exact (Finset.mem_filter.mp h1).2
          · exact (hT2 q h2).1
        rcases hqp.dvd_mul.mp hqbp with hqb | hqp'
        · exact hbT q hq hqb
        · have heq : q = p := (Nat.prime_dvd_prime_iff_eq hqp hp_prime).mp hqp'
          subst heq
          rcases Finset.mem_union.mp hq with h1 | h2
          · exact absurd (Finset.mem_range.mp (Finset.mem_filter.mp h1).1) (by omega)
          · exact hp_not_T2 h2
      · rintro ⟨_, hle, _⟩; omega
    have hg_inj : Set.InjOn g (F.sigma τ₁ : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨b1, p1⟩ h1 ⟨b2, p2⟩ h2 hgeq
      rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
      dsimp only [g] at h1 h2 hgeq
      obtain ⟨_, hb1_pos, hb1_max⟩ := hF_props b1 h1.1
      obtain ⟨_, hb2_pos, hb2_max⟩ := hF_props b2 h2.1
      have hp1_f := Finset.mem_filter.mp h1.2
      have hp2_f := Finset.mem_filter.mp h2.2
      have hlt1 : maxPrime b1 < p1 := by
        have hle : maxPrime b1 ≤ N / b1 := (Nat.le_div_iff_mul_le hb1_pos).mpr (by rw [mul_comm]; exact hb1_max)
        exact lt_of_le_of_lt hle (Finset.mem_Ioc.mp hp1_f.1).1
      have hlt2 : maxPrime b2 < p2 := by
        have hle : maxPrime b2 ≤ N / b2 := (Nat.le_div_iff_mul_le hb2_pos).mpr (by rw [mul_comm]; exact hb2_max)
        exact lt_of_le_of_lt hle (Finset.mem_Ioc.mp hp2_f.1).1
      have hp_eq : p1 = p2 := by
        have hm1 := maxPrime_mul_prime_of_gt hb1_pos hp1_f.2.1 hlt1
        have hm2 := maxPrime_mul_prime_of_gt hb2_pos hp2_f.2.1 hlt2
        rw [← hm1, hgeq, hm2]
      subst hp_eq
      have hb_eq : b1 = b2 := Nat.eq_of_mul_eq_mul_right hp1_f.2.1.pos hgeq
      subst hb_eq
      rfl
    have hcard_er : 1 + ((phiSet (v * ps) Tstar \ phiSet v Tstar).erase (ps ^ k)).card =
        (phiSet (v * ps) Tstar \ phiSet v Tstar).card := by
      have := Finset.card_erase_add_one hpsk_in; omega
    rw [← hcard_er]
    refine Nat.add_le_add_left ?_ 1
    calc ∑ b ∈ F, (τ₁ b).card = (F.sigma τ₁).card := (Finset.card_sigma F τ₁).symm
      _ = ((F.sigma τ₁).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ ((phiSet (v * ps) Tstar \ phiSet v Tstar).erase (ps ^ k)).card :=
          Finset.card_le_card hg_maps
  have h_term : ∀ b ∈ F, (τ b).card ≤ (τ₁ b).card := by
    intro b hb
    obtain ⟨_, hb1, _⟩ := hF_props b hb
    by_cases hlt : N / b < ps
    · have hempty : τ b = ∅ := by
        ext p; simp only [τ, Finset.mem_filter, Finset.mem_Icc, Finset.notMem_empty, iff_false]
        intro h; omega
      simp [hempty]
    push Not at hlt
    let Pset := (Finset.Icc ps (N / b)).filter Nat.Prime
    have hPne : Pset.Nonempty := ⟨ps, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hlt⟩, hps⟩⟩
    set q := Pset.max' hPne
    have hq_mem : q ∈ Pset := Finset.max'_mem Pset hPne
    have hq_ge : ps ≤ q := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).1
    have hq_le : q ≤ N / b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hq_mem).1).2
    have hq_prime : q.Prime := (Finset.mem_filter.mp hq_mem).2
    have hpi_eq : Nat.primeCounting (N / b) = Nat.primeCounting q := by
      rw [Nat.primeCounting, Nat.primeCounting', Nat.primeCounting, Nat.primeCounting',
        Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
      congr 1
      ext p
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hplt, hpp⟩
        by_cases hpps : p < ps
        · exact ⟨by omega, hpp⟩
        · have hp_in : p ∈ Pset :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, Nat.lt_succ_iff.mp hplt⟩, hpp⟩
          exact ⟨Nat.lt_succ_of_le (Finset.le_max' Pset p hp_in), hpp⟩
      · rintro ⟨hplt, hpp⟩
        exact ⟨by omega, hpp⟩
    have htau_ub : (τ b).card ≤ Nat.primeCounting q - Nat.primeCounting ps + 1 := by
      have hsub : τ b ⊆ (Finset.Icc ps q).filter Nat.Prime := by
        intro p hp
        have hf := Finset.mem_filter.mp hp
        have hicc := Finset.mem_Icc.mp hf.1
        have hp_in : p ∈ Pset :=
          Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_trans (le_max_left _ _) hicc.1, hicc.2⟩, hf.2.1⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨le_trans (le_max_left _ _) hicc.1, Finset.le_max' Pset p hp_in⟩, hf.2.1⟩
      have hcard_icc : ((Finset.Icc ps q).filter Nat.Prime).card =
          Nat.primeCounting q - Nat.primeCounting ps + 1 := by
        have h1 : (Finset.Icc ps q).filter Nat.Prime =
            ((Finset.range (q + 1)).filter Nat.Prime) \ ((Finset.range ps).filter Nat.Prime) := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_sdiff, Finset.mem_range]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, fun h ↦ by omega⟩
          · rintro ⟨⟨h1, hp⟩, h2⟩; refine ⟨⟨?_, by omega⟩, hp⟩; by_contra hlt'; exact h2 ⟨by omega, hp⟩
        have hsub' : (Finset.range ps).filter Nat.Prime ⊆ (Finset.range (q + 1)).filter Nat.Prime := by
          intro p hp
          have hf := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hf.1; omega), hf.2⟩
        rw [h1, Finset.card_sdiff_of_subset hsub']
        have hq_c : ((Finset.range (q + 1)).filter Nat.Prime).card = Nat.primeCounting q := by
          rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
        have hps_c : ((Finset.range ps).filter Nat.Prime).card = Nat.primeCounting ps - 1 := by
          have hps_in : ps ∈ (Finset.range (ps + 1)).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self ps), hps⟩
          have heq : (Finset.range ps).filter Nat.Prime =
              ((Finset.range (ps + 1)).filter Nat.Prime).erase ps := by
            ext p
            simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_erase]
            constructor
            · rintro ⟨hlt, hp⟩; exact ⟨by omega, by omega, hp⟩
            · rintro ⟨hne, hlt, hp⟩; exact ⟨by omega, hp⟩
          rw [heq, Finset.card_erase_of_mem hps_in, Nat.primeCounting, Nat.primeCounting',
            Nat.count_eq_card_filter_range]
        have hps_pos_pi : 1 ≤ Nat.primeCounting ps := by
          have : ps ∈ (Finset.range (ps + 1)).filter Nat.Prime :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_self ps), hps⟩
          rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
          exact Finset.card_pos.mpr ⟨ps, this⟩
        have hle_pi : Nat.primeCounting ps ≤ Nat.primeCounting q := Nat.monotone_primeCounting hq_ge
        rw [hq_c, hps_c]
        omega
      exact le_trans (Finset.card_le_card hsub) (le_of_eq hcard_icc)
    have hqps_le : q * ps ≤ M / b := by
      have hqb_le : q * b ≤ N := (Nat.le_div_iff_mul_le hb1).mp hq_le
      have hqpsb_le : q * ps * b ≤ M := by
        calc q * ps * b = (q * b) * ps := by ring
          _ ≤ N * ps := Nat.mul_le_mul_right ps hqb_le
          _ ≤ M := hM_ge
      exact (Nat.le_div_iff_mul_le hb1).mpr hqpsb_le
    have htau1_lb : Nat.primeCounting (q * ps) - Nat.primeCounting q - T2.card ≤ (τ₁ b).card := by
      let Qall := (Finset.Ioc (N / b) (q * ps)).filter Nat.Prime
      have hsub_sdiff : Qall \ T2 ⊆ τ₁ b := by
        intro p hp
        have hs := Finset.mem_sdiff.mp hp
        have hf := Finset.mem_filter.mp hs.1
        have hioc := Finset.mem_Ioc.mp hf.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hioc.1, le_trans hioc.2 hqps_le⟩,
          hf.2, hs.2⟩
      have hQall_card : Qall.card = Nat.primeCounting (q * ps) - Nat.primeCounting q := by
        have h1 : Qall = ((Finset.range (q * ps + 1)).filter Nat.Prime) \
            ((Finset.range (N / b + 1)).filter Nat.Prime) := by
          ext p
          simp only [Qall, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_sdiff, Finset.mem_range]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨by omega, hp⟩, fun h ↦ by omega⟩
          · rintro ⟨⟨h1, hp⟩, h2⟩; refine ⟨⟨?_, by omega⟩, hp⟩; by_contra hle'; exact h2 ⟨by omega, hp⟩
        have hle_nb : N / b ≤ q * ps := by
          obtain ⟨r, hr, hqr, hr2q⟩ := Nat.exists_prime_lt_and_le_two_mul q (by omega)
          have hr_gt : N / b < r := by
            by_contra hle'
            push Not at hle'
            have hr_in : r ∈ Pset :=
              Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hle'⟩, hr⟩
            have := Finset.le_max' Pset r hr_in
            omega
          nlinarith [hps3]
        have hsub' : (Finset.range (N / b + 1)).filter Nat.Prime ⊆
            (Finset.range (q * ps + 1)).filter Nat.Prime := by
          intro p hp
          have hf := Finset.mem_filter.mp hp
          exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := Finset.mem_range.mp hf.1; omega), hf.2⟩
        rw [h1, Finset.card_sdiff_of_subset hsub']
        rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
        change Nat.primeCounting (q * ps) - Nat.primeCounting (N / b) = _
        rw [hpi_eq]
      calc Nat.primeCounting (q * ps) - Nat.primeCounting q - T2.card
          = Qall.card - T2.card := by rw [hQall_card]
        _ ≤ (Qall \ T2).card := Finset.le_card_sdiff T2 Qall
        _ ≤ (τ₁ b).card := Finset.card_le_card hsub_sdiff
    have hpi_q := hpi q hq_prime hq_ge
    have hmono_pi : Nat.primeCounting ps ≤ Nat.primeCounting q := Nat.monotone_primeCounting hq_ge
    omega
  calc (phiSet v Tstar).card ≤ 1 + ∑ b ∈ F, (τ b).card := h_upper
    _ ≤ 1 + ∑ b ∈ F, (τ₁ b).card := Nat.add_le_add_left (Finset.sum_le_sum h_term) 1
    _ ≤ ((phiSet (v * ps) Tstar) \ (phiSet v Tstar)).card := h_lower

/-- Full Lemma 2 (Ahlswede-Khachatrian 1996): reduces `T = T1 ∪ T2` to `T*` via small/large
prime-power factorization. -/
theorem lemma2_phiSet {ps : ℕ} (hps : ps.Prime) (hps3 : 3 ≤ ps)
    {T1 T2 : Finset ℕ}
    (hT1 : ∀ p ∈ T1, p.Prime ∧ p < ps)
    (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    (hpi : ∀ q : ℕ, q.Prime → ps ≤ q →
      2 * Nat.primeCounting q - Nat.primeCounting ps + 1 + T2.card ≤ Nat.primeCounting (q * ps))
    (u : ℚ) (hu : 0 ≤ u) :
    2 * (phiSet u (T1 ∪ T2)).card ≤ (phiSet (u * ps) (T1 ∪ T2)).card := by
  let T := T1 ∪ T2
  let Tstar := (Finset.range ps).filter Nat.Prime ∪ T2
  have hsub_phi : phiSet u T ⊆ phiSet (u * ps) T :=
    phiSet_mono (le_mul_of_one_le_right hu (by exact_mod_cast hps.one_lt.le)) T
  have hsplit : (phiSet (u * ps) T).card = (phiSet u T).card + (phiSet (u * ps) T \ phiSet u T).card := by
    have := Finset.card_sdiff_add_card_eq_card hsub_phi; omega
  suffices hdiff : (phiSet u T).card ≤ (phiSet (u * ps) T \ phiSet u T).card by
    change 2 * (phiSet u T).card ≤ (phiSet (u * ps) T).card; omega
  let Psi := (phiSet u T).filter fun a ↦ ∀ p ∈ a.primeFactors, p < ps
  let D : ℕ → Finset ℕ := fun a ↦ phiSet (u / (a : ℚ)) Tstar
  let D0 : ℕ → Finset ℕ := fun a ↦ phiSet (u * ps / (a : ℚ)) Tstar \ phiSet (u / (a : ℚ)) Tstar
  let sp : ℕ → ℕ := fun m ↦ ∏ p ∈ m.primeFactors.filter (· < ps), p ^ m.factorization p
  have h_le_sigma : (phiSet u T).card ≤ ∑ a ∈ Psi, (D a).card := by
    let f : ℕ → Σ _ : ℕ, ℕ := fun m ↦ ⟨sp m, m / sp m⟩
    have hf_maps : (phiSet u T).image f ⊆ Psi.sigma D := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hm1, hmfl, hmT⟩ := mem_phiSet_iff.mp hm
      obtain ⟨ha_dvd, ha_pos, ha_pf, hd_pf⟩ := primeFactors_dvd_small_large ps m (by omega)
      set a := sp m
      set d := m / a
      have had : a * d = m := Nat.mul_div_cancel' ha_dvd
      have ha_in : a ∈ Psi := by
        refine Finset.mem_filter.mpr ⟨mem_phiSet_iff.mpr ⟨ha_pos, le_trans (Nat.le_of_dvd (by omega) ha_dvd) hmfl,
          fun p hp hpa ↦ hmT p hp (dvd_trans hpa ha_dvd)⟩, ha_pf⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at had; omega
      have hd_le : d ≤ ⌊u / (a : ℚ)⌋₊ := by
        rw [floor_div_nat_eq hu ha_pos, Nat.le_div_iff_mul_le ha_pos]
        rw [mul_comm, had]; exact hmfl
      have hd_in : d ∈ D a := by
        rw [mem_phiSet_iff]
        refine ⟨hd_pos, hd_le, fun p hp hpd ↦ ?_⟩
        rcases Finset.mem_union.mp hp with h1 | h2
        · have hpp := (Finset.mem_filter.mp h1).2
          have hplt := Finset.mem_range.mp (Finset.mem_filter.mp h1).1
          have := hd_pf p (Nat.mem_primeFactors.mpr ⟨hpp, hpd, by omega⟩)
          omega
        · exact hmT p (Finset.mem_union_right _ h2) (dvd_trans hpd (Nat.div_dvd_of_dvd ha_dvd))
      exact Finset.mem_sigma.mpr ⟨ha_in, hd_in⟩
    have hf_inj : Set.InjOn f (phiSet u T : Set ℕ) := by
      intro m1 hm1 m2 hm2 hfeq
      have h1 := (mem_phiSet_iff.mp hm1).1
      have h2 := (mem_phiSet_iff.mp hm2).1
      have hdvd1 := (primeFactors_dvd_small_large ps m1 (by omega)).1
      have hdvd2 := (primeFactors_dvd_small_large ps m2 (by omega)).1
      have hfst : sp m1 = sp m2 := congrArg Sigma.fst hfeq
      have hsnd : m1 / sp m1 = m2 / sp m2 := by simpa [f] using congrArg Sigma.snd hfeq
      calc m1 = sp m1 * (m1 / sp m1) := (Nat.mul_div_cancel' hdvd1).symm
        _ = sp m2 * (m2 / sp m2) := by rw [hsnd, hfst]
        _ = m2 := Nat.mul_div_cancel' hdvd2
    calc (phiSet u T).card = ((phiSet u T).image f).card := (Finset.card_image_of_injOn hf_inj).symm
      _ ≤ (Psi.sigma D).card := Finset.card_le_card hf_maps
      _ = ∑ a ∈ Psi, (D a).card := Finset.card_sigma Psi D
  have h_sigma_le : ∑ a ∈ Psi, (D0 a).card ≤ (phiSet (u * ps) T \ phiSet u T).card := by
    let g : (Σ _ : ℕ, ℕ) → ℕ := fun x ↦ x.1 * x.2
    have hg_maps : (Psi.sigma D0).image g ⊆ phiSet (u * ps) T \ phiSet u T := by
      intro m hm
      obtain ⟨⟨a, d⟩, had, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_sigma] at had
      dsimp only at had
      have ha_phi := (Finset.mem_filter.mp had.1).1
      obtain ⟨ha1, _, haT⟩ := mem_phiSet_iff.mp ha_phi
      have hd_sdiff := Finset.mem_sdiff.mp had.2
      obtain ⟨hd1, hd_le, hdT⟩ := mem_phiSet_iff.mp hd_sdiff.1
      have hd_gt : ⌊u / (a : ℚ)⌋₊ < d := by
        by_contra hle
        push Not at hle
        exact hd_sdiff.2 (mem_phiSet_iff.mpr ⟨hd1, hle, hdT⟩)
      have had_le : a * d ≤ ⌊u * ps⌋₊ := by
        rw [floor_div_nat_eq (mul_nonneg hu (by positivity)) ha1] at hd_le
        have := (Nat.le_div_iff_mul_le ha1).mp hd_le
        rwa [mul_comm] at this
      have had_gt : ⌊u⌋₊ < a * d := by
        rw [floor_div_nat_eq hu ha1] at hd_gt
        have := Nat.div_add_mod ⌊u⌋₊ a
        have := Nat.mod_lt ⌊u⌋₊ ha1
        nlinarith
      rw [Finset.mem_sdiff, mem_phiSet_iff, mem_phiSet_iff]
      dsimp only [g]
      refine ⟨⟨by nlinarith, had_le, ?_⟩, ?_⟩
      · intro p hp hpad
        have hpp : p.Prime := by
          rcases Finset.mem_union.mp hp with h1 | h2
          · exact (hT1 p h1).1
          · exact (hT2 p h2).1
        rcases hpp.dvd_mul.mp hpad with hpa | hpd
        · exact haT p hp hpa
        · rcases Finset.mem_union.mp hp with h1 | h2
          · exact hdT p (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hT1 p h1).2, hpp⟩)) hpd
          · exact hdT p (Finset.mem_union_right _ h2) hpd
      · rintro ⟨_, hle, _⟩; omega
    have hg_inj : Set.InjOn g (Psi.sigma D0 : Set (Σ _ : ℕ, ℕ)) := by
      rintro ⟨a1, d1⟩ h1 ⟨a2, d2⟩ h2 hgeq
      rw [Finset.mem_coe, Finset.mem_sigma] at h1 h2
      dsimp only [g] at h1 h2 hgeq
      have ha1_pos : 0 < a1 := (mem_phiSet_iff.mp (Finset.mem_filter.mp h1.1).1).1
      have ha2_pos : 0 < a2 := (mem_phiSet_iff.mp (Finset.mem_filter.mp h2.1).1).1
      have hd1_pos : 0 < d1 := (mem_phiSet_iff.mp (Finset.mem_sdiff.mp h1.2).1).1
      have hd2_pos : 0 < d2 := (mem_phiSet_iff.mp (Finset.mem_sdiff.mp h2.2).1).1
      have h1d : ∀ p ∈ d1.primeFactors, ps ≤ p := by
        intro p hp
        by_contra hlt; push Not at hlt
        exact (mem_phiSet_iff.mp (Finset.mem_sdiff.mp h1.2).1).2.2 p
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
            Nat.prime_of_mem_primeFactors hp⟩)) (Nat.dvd_of_mem_primeFactors hp)
      have h2d : ∀ p ∈ d2.primeFactors, ps ≤ p := by
        intro p hp
        by_contra hlt; push Not at hlt
        exact (mem_phiSet_iff.mp (Finset.mem_sdiff.mp h2.2).1).2.2 p
          (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt,
            Nat.prime_of_mem_primeFactors hp⟩)) (Nat.dvd_of_mem_primeFactors hp)
      obtain ⟨rfl, rfl⟩ := smallPart_mul_unique ha1_pos hd1_pos ha2_pos hd2_pos
        (Finset.mem_filter.mp h1.1).2 h1d (Finset.mem_filter.mp h2.1).2 h2d hgeq
      rfl
    calc ∑ a ∈ Psi, (D0 a).card = (Psi.sigma D0).card := (Finset.card_sigma Psi D0).symm
      _ = ((Psi.sigma D0).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (phiSet (u * ps) T \ phiSet u T).card := Finset.card_le_card hg_maps
  refine le_trans h_le_sigma (le_trans ?_ h_sigma_le)
  apply Finset.sum_le_sum
  intro a _
  have hmul_div : u / (a : ℚ) * (ps : ℚ) = u * (ps : ℚ) / (a : ℚ) := by ring
  dsimp [D, D0]
  rw [← hmul_div]
  exact lemma2_core hps hps3 hT2 hpi (u / (a : ℚ)) (div_nonneg hu (by positivity))

/-! ### Inclusion-Exclusion bounds and sufficient condition (3.18) -/

lemma sum_powerset_neg_one_pow_card {R : Type*} [CommRing R] {S : Finset ℕ} (hne : S.Nonempty) :
    ∑ T ∈ S.powerset, (-1 : R) ^ T.card = 0 := by
  have h1 : ∏ _a ∈ S, ((1 : R) + (-1 : R)) = ∑ T ∈ S.powerset, ∏ _a ∈ T, (-1 : R) :=
    Finset.prod_one_add _
  have h0 : ∏ _a ∈ S, ((1 : R) + (-1 : R)) = 0 := by
    obtain ⟨a, ha⟩ := hne
    exact Finset.prod_eq_zero ha (by ring)
  rw [h0] at h1
  simpa [Finset.prod_const] using h1.symm

lemma card_multiples_Icc (N d : ℕ) (hd : 0 < d) :
    ((Finset.Icc 1 N).filter (d ∣ ·)).card = N / d := by
  have hbij : (Finset.Icc 1 N).filter (d ∣ ·) = (Finset.Icc 1 (N / d)).image (d * ·) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
    constructor
    · rintro ⟨⟨hm1, hmN⟩, ⟨k, rfl⟩⟩
      have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm1; omega
      have hkN : k ≤ N / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hmN)
      exact ⟨k, ⟨hk1, hkN⟩, rfl⟩
    · rintro ⟨k, ⟨hk1, hkN⟩, rfl⟩
      have hkd : d * k ≤ N := by
        have := (Nat.le_div_iff_mul_le hd).mp hkN; rw [mul_comm]; exact this
      exact ⟨⟨by nlinarith, hkd⟩, ⟨k, rfl⟩⟩
  rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Nat.eq_of_mul_eq_mul_left hd h)]
  simp

lemma prod_dvd_iff_forall_dvd {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {x : ℕ} :
    (∏ p ∈ S, p) ∣ x ↔ ∀ p ∈ S, p ∣ x := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    rw [Finset.prod_cons]
    have ha : a.Prime := hS a (Finset.mem_cons_self a s)
    have hs : ∀ p ∈ s, p.Prime := fun p hp ↦ hS p (Finset.mem_cons_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      refine Nat.Coprime.prod_right fun p hp ↦ ?_
      have hne : a ≠ p := fun h ↦ has (h ▸ hp)
      exact (ha.coprime_iff_not_dvd).mpr fun hd ↦ hne ((Nat.prime_dvd_prime_iff_eq ha (hs p hp)).mp hd)
    have hmul : a * (∏ p ∈ s, p) ∣ x ↔ a ∣ x ∧ (∏ p ∈ s, p) ∣ x :=
      ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
       fun ⟨h1, h2⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hmul, ih hs]
    simp only [Finset.mem_cons, forall_eq_or_imp]

lemma phiSet_card_ie_exact (u : ℚ) {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) :
    ((phiSet u T).card : ℚ) =
      ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card * (⌊u⌋₊ / ∏ p ∈ S, p : ℕ) := by
  have h1 : ((phiSet u T).card : ℚ) =
      ∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ S ∈ (T.filter (· ∣ x)).powerset, (-1 : ℚ) ^ S.card := by
    rw [phiSet, Finset.card_filter, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro x _
    split_ifs with h
    · have hempty : T.filter (· ∣ x) = ∅ := by
        ext p; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
        rintro ⟨hpT, hpx⟩; exact h p hpT hpx
      rw [hempty]; simp
    · have hne : (T.filter (· ∣ x)).Nonempty := by
        push Not at h
        obtain ⟨p, hpT, hpx⟩ := h
        exact ⟨p, Finset.mem_filter.mpr ⟨hpT, hpx⟩⟩
      rw [Nat.cast_zero]
      exact (sum_powerset_neg_one_pow_card hne).symm
  rw [h1]
  have h2 : ∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ S ∈ (T.filter (· ∣ x)).powerset, (-1 : ℚ) ^ S.card =
      ∑ x ∈ Finset.Icc 1 ⌊u⌋₊, ∑ S ∈ T.powerset,
        if (∏ p ∈ S, p) ∣ x then (-1 : ℚ) ^ S.card else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ ↦ rfl)
    ext S
    simp only [Finset.mem_powerset, Finset.mem_filter]
    constructor
    · intro hsub
      have hST : S ⊆ T := fun p hp ↦ (Finset.mem_filter.mp (hsub hp)).1
      refine ⟨hST, (prod_dvd_iff_forall_dvd (fun p hp ↦ hT p (hST hp))).mpr ?_⟩
      exact fun p hp ↦ (Finset.mem_filter.mp (hsub hp)).2
    · rintro ⟨hST, hdvd⟩ p hp
      exact Finset.mem_filter.mpr ⟨hST hp,
        (prod_dvd_iff_forall_dvd (fun q hq ↦ hT q (hST hq))).mp hdvd p hp⟩
  rw [h2, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S hS
  have hST : S ⊆ T := Finset.mem_powerset.mp hS
  have hd_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hT p (hST hp)).pos
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    card_multiples_Icc ⌊u⌋₊ (∏ p ∈ S, p) hd_pos, mul_comm]

lemma card_powerset_even_odd {T : Finset ℕ} (hne : T.Nonempty) :
    (T.powerset.filter (fun S ↦ Even S.card)).card = 2 ^ (T.card - 1) ∧
    (T.powerset.filter (fun S ↦ Odd S.card)).card = 2 ^ (T.card - 1) := by
  have hsum : (T.powerset.filter (fun S ↦ Even S.card)).card +
      (T.powerset.filter (fun S ↦ Odd S.card)).card = 2 ^ T.card := by
    have h1 : (T.powerset.filter (fun S ↦ Odd S.card)) =
        (T.powerset.filter (fun S ↦ ¬ Even S.card)) := by
      ext S; simp [Nat.not_even_iff_odd]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_powerset]
  have hdiff : ((T.powerset.filter (fun S ↦ Even S.card)).card : ℤ) -
      ((T.powerset.filter (fun S ↦ Odd S.card)).card : ℤ) = 0 := by
    have h0 : ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card = 0 :=
      sum_powerset_neg_one_pow_card hne
    have hsplit : ∑ S ∈ T.powerset, (-1 : ℤ) ^ S.card =
        (∑ S ∈ T.powerset.filter (fun S ↦ Even S.card), (-1 : ℤ) ^ S.card) +
        (∑ S ∈ T.powerset.filter (fun S ↦ ¬ Even S.card), (-1 : ℤ) ^ S.card) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hev : ∑ S ∈ T.powerset.filter (fun S ↦ Even S.card), (-1 : ℤ) ^ S.card =
        ((T.powerset.filter (fun S ↦ Even S.card)).card : ℤ) := by
      rw [Finset.sum_congr rfl (fun S hS ↦ (Finset.mem_filter.mp hS).2.neg_one_pow)]
      simp
    have hodd : ∑ S ∈ T.powerset.filter (fun S ↦ ¬ Even S.card), (-1 : ℤ) ^ S.card =
        -((T.powerset.filter (fun S ↦ Odd S.card)).card : ℤ) := by
      have h1 : (T.powerset.filter (fun S ↦ ¬ Even S.card)) =
          (T.powerset.filter (fun S ↦ Odd S.card)) := by
        ext S; simp [Nat.not_even_iff_odd]
      rw [h1, Finset.sum_congr rfl (fun S hS ↦ (Finset.mem_filter.mp hS).2.neg_one_pow)]
      simp
    linarith
  have hpos : 1 ≤ T.card := Finset.card_pos.mpr hne
  have hpow : 2 ^ T.card = 2 * 2 ^ (T.card - 1) := by
    conv_lhs => rw [show T.card = (T.card - 1) + 1 by omega, pow_succ']
  omega

lemma prod_one_sub_inv_eq_powerset_sum {T : Finset ℕ} :
    ∏ p ∈ T, (1 - (1 : ℚ) / p) = ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card / ∏ p ∈ S, (p : ℚ) := by
  have h : ∏ p ∈ T, (1 + (-(1 : ℚ) / p)) =
      ∑ S ∈ T.powerset, ∏ p ∈ S, (-(1 : ℚ) / p) := by
    rw [Finset.prod_one_add]
  have heq1 : ∏ p ∈ T, (1 - (1 : ℚ) / p) = ∏ p ∈ T, (1 + (-(1 : ℚ) / p)) := by
    apply Finset.prod_congr rfl; intro p _; ring
  rw [heq1, h]
  apply Finset.sum_congr rfl
  intro S _
  have : ∏ p ∈ S, (-(1 : ℚ) / p) = ∏ p ∈ S, ((-1 : ℚ) * ((p : ℚ)⁻¹)) := by
    apply Finset.prod_congr rfl; intro p _; ring
  rw [this, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_inv_distrib, div_eq_mul_inv]

lemma phiSet_card_ie_bounds {u : ℚ} (hu : 0 ≤ u) {T : Finset ℕ}
    (hT : ∀ p ∈ T, p.Prime) (hne : T.Nonempty) :
    u * (∏ p ∈ T, (1 - (1 : ℚ) / p)) - (2 : ℚ) ^ (T.card - 1) ≤ (phiSet u T).card ∧
    ((phiSet u T).card : ℚ) ≤ u * (∏ p ∈ T, (1 - (1 : ℚ) / p)) + (2 : ℚ) ^ (T.card - 1) := by
  rw [phiSet_card_ie_exact u hT, prod_one_sub_inv_eq_powerset_sum, Finset.mul_sum]
  obtain ⟨hev_card, hodd_card⟩ := card_powerset_even_odd hne
  have hdiff_eq : (∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card * ((⌊u⌋₊ / ∏ p ∈ S, p : ℕ) : ℚ)) -
      (∑ S ∈ T.powerset, u * ((-1 : ℚ) ^ S.card / ∏ p ∈ S, (p : ℚ))) =
      ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card * (((⌊u⌋₊ / ∏ p ∈ S, p : ℕ) : ℚ) - u / ∏ p ∈ S, (p : ℚ)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro S _
    ring
  have hterm_bounds : ∀ S ∈ T.powerset,
      (-1 : ℚ) ≤ ((⌊u⌋₊ / ∏ p ∈ S, p : ℕ) : ℚ) - u / ∏ p ∈ S, (p : ℚ) ∧
      ((⌊u⌋₊ / ∏ p ∈ S, p : ℕ) : ℚ) - u / ∏ p ∈ S, (p : ℚ) ≤ 0 := by
    intro S hS
    have hST := Finset.mem_powerset.mp hS
    have hd_pos : 0 < ∏ p ∈ S, p := Finset.prod_pos fun p hp ↦ (hT p (hST hp)).pos
    have hcast : ((∏ p ∈ S, p : ℕ) : ℚ) = ∏ p ∈ S, (p : ℚ) := Nat.cast_prod _ _
    rw [← hcast, ← floor_div_nat_eq hu hd_pos]
    have hle : (⌊u / ((∏ p ∈ S, p : ℕ) : ℚ)⌋₊ : ℚ) ≤ u / ((∏ p ∈ S, p : ℕ) : ℚ) :=
      Nat.floor_le (div_nonneg hu (by positivity))
    have hlt : u / ((∏ p ∈ S, p : ℕ) : ℚ) < (⌊u / ((∏ p ∈ S, p : ℕ) : ℚ)⌋₊ : ℚ) + 1 :=
      Nat.lt_floor_add_one _
    constructor <;> linarith
  have hdiff_le : ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card *
      (((⌊u⌋₊ / ∏ p ∈ S, p : ℕ) : ℚ) - u / ∏ p ∈ S, (p : ℚ)) ≤ (2 : ℚ) ^ (T.card - 1) := by
    calc _ ≤ ∑ S ∈ T.powerset, (if Odd S.card then (1 : ℚ) else 0) := by
          apply Finset.sum_le_sum
          intro S hS
          obtain ⟨h1, h2⟩ := hterm_bounds S hS
          by_cases ho : Odd S.card
          · simp only [ho, ↓reduceIte, ho.neg_one_pow]; linarith
          · have he : Even S.card := Nat.not_odd_iff_even.mp ho
            simp only [ho, ↓reduceIte, he.neg_one_pow]; linarith
      _ = ((T.powerset.filter (fun S ↦ Odd S.card)).card : ℚ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = (2 : ℚ) ^ (T.card - 1) := by rw [hodd_card]; push_cast; rfl
  have hdiff_ge : -(2 : ℚ) ^ (T.card - 1) ≤ ∑ S ∈ T.powerset, (-1 : ℚ) ^ S.card *
      (((⌊u⌋₊ / ∏ p ∈ S, p : ℕ) : ℚ) - u / ∏ p ∈ S, (p : ℚ)) := by
    calc -(2 : ℚ) ^ (T.card - 1)
        = -((T.powerset.filter (fun S ↦ Even S.card)).card : ℚ) := by rw [hev_card]; push_cast; rfl
      _ = ∑ S ∈ T.powerset, (if Even S.card then (-1 : ℚ) else 0) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
      _ ≤ _ := by
          apply Finset.sum_le_sum
          intro S hS
          obtain ⟨h1, h2⟩ := hterm_bounds S hS
          by_cases he : Even S.card
          · simp only [he, ↓reduceIte, he.neg_one_pow]; linarith
          · have ho : Odd S.card := Nat.not_even_iff_odd.mp he
            simp only [he, ↓reduceIte, ho.neg_one_pow]; linarith
  constructor <;> linarith

/-- Sufficient condition (3.18) implies `2 |φ(u, T)| ≤ |φ(u * ps, T)|`. -/
theorem theorem3_of_318 {ps : ℕ} (_hps : ps.Prime) (hps3 : 3 ≤ ps)
    {T1 T2 : Finset ℕ}
    (hT1 : ∀ p ∈ T1, p.Prime ∧ p < ps)
    (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    (hT2_ne : T2.Nonempty)
    {u : ℚ} (hu : 0 ≤ u)
    (hu_lb : (∏ p ∈ T2, (p : ℚ)) / (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1), (p : ℚ)) ≤ u)
    (h318 : 3 * 2 ^ T2.card * (∏ p ∈ (Finset.Icc 1 ps).filter Nat.Prime, p) ≤
      (ps - 2) * (∏ p ∈ T2, (p - 1))) :
    2 * (phiSet u (T1 ∪ T2)).card ≤ (phiSet (u * ps) (T1 ∪ T2)).card := by
  let T := T1 ∪ T2
  let Pps := (Finset.Icc 1 ps).filter Nat.Prime
  let T3 := Pps \ T1
  have hT_prime : ∀ p ∈ T, p.Prime := fun p hp ↦ by
    rcases Finset.mem_union.mp hp with h1 | h2
    · exact (hT1 p h1).1
    · exact (hT2 p h2).1
  have hT_ne : T.Nonempty := hT2_ne.mono Finset.subset_union_right
  have hdisj12 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have := (hT1 p hp1).2; have := (hT2 p hp2).2; omega
  have hT1_sub : T1 ⊆ Pps := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(hT1 p hp).1.one_lt.le, (hT1 p hp).2.le⟩, (hT1 p hp).1⟩
  have hPps_prod : (∏ p ∈ Pps, (p : ℚ)) = (∏ p ∈ T1, (p : ℚ)) * (∏ p ∈ T3, (p : ℚ)) := by
    rw [mul_comm, ← Finset.prod_sdiff hT1_sub]
  have hPps_pos : (0 : ℚ) < ∏ p ∈ Pps, (p : ℚ) :=
    Finset.prod_pos fun p hp ↦ by exact_mod_cast (Finset.mem_filter.mp hp).2.pos
  have hT1_pos : (0 : ℚ) < ∏ p ∈ T1, (p : ℚ) :=
    Finset.prod_pos fun p hp ↦ by exact_mod_cast (hT1 p hp).1.pos
  have hT2_pos : (0 : ℚ) < ∏ p ∈ T2, (p : ℚ) :=
    Finset.prod_pos fun p hp ↦ by exact_mod_cast (hT2 p hp).1.pos
  have hT3_pos : (0 : ℚ) < ∏ p ∈ T3, (p : ℚ) :=
    Finset.prod_pos fun p hp ↦ by exact_mod_cast (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
  have hT1_prod_ge : 2 ^ T1.card ≤ 2 * ∏ p ∈ T1, (p - 1) := by
    by_cases h2 : 2 ∈ T1
    · have hprod : ∏ p ∈ T1, (p - 1) = (2 - 1) * ∏ p ∈ T1.erase 2, (p - 1) :=
        (Finset.mul_prod_erase T1 (fun p ↦ p - 1) h2).symm
      rw [hprod]
      have hge : 2 ^ (T1.erase 2).card ≤ ∏ p ∈ T1.erase 2, (p - 1) := by
        calc 2 ^ (T1.erase 2).card = ∏ _p ∈ T1.erase 2, 2 := by simp
          _ ≤ ∏ p ∈ T1.erase 2, (p - 1) := by
            apply Finset.prod_le_prod
            intro p hp
            have hpp := (hT1 p (Finset.mem_of_mem_erase hp)).1
            have hne := Finset.ne_of_mem_erase hp
            have := hpp.two_le; omega
      have hcard : (T1.erase 2).card + 1 = T1.card := Finset.card_erase_add_one h2
      rw [← hcard, pow_succ']
      omega
    · have hge : 2 ^ T1.card ≤ ∏ p ∈ T1, (p - 1) := by
        calc 2 ^ T1.card = ∏ _p ∈ T1, 2 := by simp
          _ ≤ ∏ p ∈ T1, (p - 1) := by
            apply Finset.prod_le_prod
            intro p hp
            have hpp := (hT1 p hp).1
            have hne : p ≠ 2 := fun h ↦ h2 (h ▸ hp)
            have := hpp.two_le; omega
      omega
  have h316 : 3 * (2 : ℚ) ^ (T.card - 1) ≤ u * ((ps : ℚ) - 2) * ∏ p ∈ T, (1 - (1 : ℚ) / p) := by
    have hprod_T : ∏ p ∈ T, (1 - (1 : ℚ) / p) =
        ((∏ p ∈ T1, ((p - 1 : ℕ) : ℚ)) / (∏ p ∈ T1, (p : ℚ))) *
        ((∏ p ∈ T2, ((p - 1 : ℕ) : ℚ)) / (∏ p ∈ T2, (p : ℚ))) := by
      rw [Finset.prod_union hdisj12]
      have hfactor : ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime) →
          ∏ p ∈ S, (1 - (1 : ℚ) / p) = (∏ p ∈ S, ((p - 1 : ℕ) : ℚ)) / (∏ p ∈ S, (p : ℚ)) := by
        intro S hS
        rw [← Finset.prod_div_distrib]
        apply Finset.prod_congr rfl
        intro p hp
        have hp1 : 1 ≤ p := (hS p hp).one_lt.le
        have hpQ : (p : ℚ) ≠ 0 := by exact_mod_cast (hS p hp).ne_zero
        rw [Nat.cast_sub hp1, Nat.cast_one]
        field_simp [hpQ]
      rw [hfactor T1 (fun p hp ↦ (hT1 p hp).1), hfactor T2 (fun p hp ↦ (hT2 p hp).1)]
    have hT_card : T.card = T1.card + T2.card := Finset.card_union_of_disjoint hdisj12
    have hpow_T : (2 : ℚ) ^ T1.card * (2 : ℚ) ^ T2.card = 2 * (2 : ℚ) ^ (T.card - 1) := by
      have hpos : 1 ≤ T.card := Finset.card_pos.mpr hT_ne
      rw [← pow_add, ← hT_card]
      conv_lhs => rw [show T.card = (T.card - 1) + 1 by omega, pow_succ']
    have hnat_ineq : 3 * (2 ^ T1.card * 2 ^ T2.card) * (∏ p ∈ Pps, p) ≤
        2 * ((ps - 2) * (∏ p ∈ T1, (p - 1)) * (∏ p ∈ T2, (p - 1))) := by
      calc 3 * (2 ^ T1.card * 2 ^ T2.card) * (∏ p ∈ Pps, p)
          = 2 ^ T1.card * (3 * 2 ^ T2.card * (∏ p ∈ Pps, p)) := by ring
        _ ≤ (2 * ∏ p ∈ T1, (p - 1)) * ((ps - 2) * ∏ p ∈ T2, (p - 1)) :=
            Nat.mul_le_mul hT1_prod_ge h318
        _ = 2 * ((ps - 2) * (∏ p ∈ T1, (p - 1)) * (∏ p ∈ T2, (p - 1))) := by ring
    have hQ_ineq : 3 * (2 * (2 : ℚ) ^ (T.card - 1)) * (∏ p ∈ Pps, (p : ℚ)) ≤
        2 * (((ps : ℚ) - 2) * (∏ p ∈ T1, ((p - 1 : ℕ) : ℚ)) * (∏ p ∈ T2, ((p - 1 : ℕ) : ℚ))) := by
      rw [← hpow_T]
      have hcast : ((3 * (2 ^ T1.card * 2 ^ T2.card) * (∏ p ∈ Pps, p) : ℕ) : ℚ) ≤
          ((2 * ((ps - 2) * (∏ p ∈ T1, (p - 1)) * (∏ p ∈ T2, (p - 1))) : ℕ) : ℚ) := by
        exact_mod_cast hnat_ineq
      push_cast [Nat.cast_sub (by omega : 2 ≤ ps)] at hcast
      exact hcast
    have hstep1 : 3 * (2 : ℚ) ^ (T.card - 1) ≤
        ((ps : ℚ) - 2) * ((∏ p ∈ T1, ((p - 1 : ℕ) : ℚ)) * (∏ p ∈ T2, ((p - 1 : ℕ) : ℚ))) /
        (∏ p ∈ Pps, (p : ℚ)) := by
      rw [le_div_iff₀ hPps_pos]
      linarith
    have hstep2 : ((ps : ℚ) - 2) * ((∏ p ∈ T1, ((p - 1 : ℕ) : ℚ)) * (∏ p ∈ T2, ((p - 1 : ℕ) : ℚ))) /
        (∏ p ∈ Pps, (p : ℚ)) =
        ((∏ p ∈ T2, (p : ℚ)) / (∏ p ∈ T3, (p : ℚ))) * ((ps : ℚ) - 2) * ∏ p ∈ T, (1 - (1 : ℚ) / p) := by
      rw [hprod_T, hPps_prod]
      field_simp [hT1_pos.ne', hT2_pos.ne', hT3_pos.ne']
    have hnonneg : 0 ≤ ((ps : ℚ) - 2) * ∏ p ∈ T, (1 - (1 : ℚ) / p) := by
      have h3Q : (3 : ℚ) ≤ ps := by exact_mod_cast hps3
      apply mul_nonneg (by linarith)
      apply Finset.prod_nonneg
      intro p hp
      have hp1 : (1 : ℚ) ≤ p := by exact_mod_cast (hT_prime p hp).one_lt.le
      have : (1 : ℚ) / p ≤ 1 := (div_le_one (by linarith)).mpr hp1
      linarith
    calc 3 * (2 : ℚ) ^ (T.card - 1)
        ≤ ((∏ p ∈ T2, (p : ℚ)) / (∏ p ∈ T3, (p : ℚ))) * ((ps : ℚ) - 2) *
            ∏ p ∈ T, (1 - (1 : ℚ) / p) := hstep2 ▸ hstep1
      _ ≤ u * (((ps : ℚ) - 2) * ∏ p ∈ T, (1 - (1 : ℚ) / p)) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hu_lb hnonneg
      _ = u * ((ps : ℚ) - 2) * ∏ p ∈ T, (1 - (1 : ℚ) / p) := by ring
  obtain ⟨_, hub⟩ := phiSet_card_ie_bounds (u := u) hu hT_prime hT_ne
  obtain ⟨hlb, _⟩ := phiSet_card_ie_bounds (u := u * ps) (mul_nonneg hu (by positivity)) hT_prime hT_ne
  have hQ : (2 * (phiSet u T).card : ℚ) ≤ ((phiSet (u * ps) T).card : ℚ) := by linarith
  exact_mod_cast hQ

/-! ### Verification of (3.18) for all threshold ranges -/

lemma prod_map_sort_eq (S : Finset ℕ) (f : ℕ → ℕ) :
    ((S.sort (· ≤ ·)).map f).prod = ∏ p ∈ S, f p := by
  have hp : (S.sort (· ≤ ·)).Perm S.toList := S.sort_perm_toList (· ≤ ·)
  rw [(hp.map f).prod_eq, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList,
    Finset.prod_eq_multiset_prod]

lemma list_prod_le_of_getElem {A B : List ℕ} (hAB : A.length = B.length)
    (hle : ∀ i : Fin A.length, A[i] ≤ B[i.1]'(hAB ▸ i.isLt)) : A.prod ≤ B.prod := by
  induction A generalizing B with
  | nil =>
    cases B with
    | nil => simp
    | cons _ _ => simp at hAB
  | cons a as ih =>
    cases B with
    | nil => simp at hAB
    | cons b bs =>
      simp only [List.prod_cons]
      have h0 : a ≤ b := hle ⟨0, by simp⟩
      have htail : as.length = bs.length := by simpa using hAB
      exact Nat.mul_le_mul h0 (ih htail fun i ↦ hle ⟨i.1 + 1, by simp [i.isLt]⟩)

lemma prod_sub_one_ge_of_lower_list {ps : ℕ} (hps3 : 3 ≤ ps)
    {T2 : Finset ℕ} (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    {L : List ℕ} (hL_len : L.length ≤ T2.card)
    (hL_bound : ∀ i : Fin L.length, L[i] ≤ (T2.sort (· ≤ ·))[i]'(lt_of_lt_of_le i.isLt (by simpa using hL_len))) :
    2 ^ (T2.card - L.length) * (L.map (· - 1)).prod ≤ ∏ p ∈ T2, (p - 1) := by
  set S := T2.sort (· ≤ ·)
  have hS_len : S.length = T2.card := Finset.length_sort _
  rw [← prod_map_sort_eq T2 (· - 1)]
  change _ ≤ (S.map (· - 1)).prod
  have hsplit : S = S.take L.length ++ S.drop L.length := (List.take_append_drop L.length S).symm
  conv_rhs => rw [hsplit, List.map_append, List.prod_append, mul_comm]
  apply Nat.mul_le_mul
  · have hdrop_len : (S.drop L.length).length = T2.card - L.length := by
      rw [List.length_drop, hS_len]
    have h2_le : ∀ p ∈ S.drop L.length, 2 ≤ p - 1 := by
      intro p hp
      have hpT2 : p ∈ T2 := (Finset.mem_sort _).mp (List.mem_of_mem_drop hp)
      have := (hT2 p hpT2).2; omega
    have hprod_ge : ∀ l : List ℕ, (∀ x ∈ l, 2 ≤ x) → 2 ^ l.length ≤ l.prod := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))
    have h1 := hprod_ge ((S.drop L.length).map (· - 1)) (by
      intro y hy; obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hy; exact h2_le p hp)
    rw [List.length_map, hdrop_len] at h1
    exact h1
  · have htake_len : (S.take L.length).length = L.length := by rw [List.length_take]; omega
    apply list_prod_le_of_getElem (by rw [List.length_map, List.length_map, htake_len])
    intro i
    simp only [Fin.getElem_fin, List.getElem_map, List.getElem_take]
    exact Nat.sub_le_sub_right (hL_bound ⟨i.1, by simpa using i.isLt⟩) 1

lemma cond318_large_ps {ps : ℕ} (hps31 : 31 ≤ ps)
    {T2 : Finset ℕ} (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    (hr : 4 * Nat.primeCounting ps ≤ 3 * T2.card) :
    3 * 2 ^ T2.card * (∏ p ∈ (Finset.Icc 1 ps).filter Nat.Prime, p) ≤
      (ps - 2) * (∏ p ∈ T2, (p - 1)) := by
  let Pps := (Finset.Icc 1 ps).filter Nat.Prime
  have hPps_card : Pps.card = Nat.primeCounting ps := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1; ext p; simp only [Pps, Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨Nat.lt_succ_of_le hle, hp⟩,
           fun ⟨hlt, hp⟩ ↦ ⟨⟨hp.one_lt.le, Nat.lt_succ_iff.mp hlt⟩, hp⟩⟩
  set s := Pps.card
  set r := T2.card
  have hs_le_r : s ≤ r := by omega
  set S := T2.sort (· ≤ ·)
  set Plist := Pps.sort (· ≤ ·)
  have hS_len : S.length = r := Finset.length_sort _
  have hP_len : Plist.length = s := Finset.length_sort _
  have hP_prod : ∏ p ∈ Pps, p = Plist.prod := by
    have h := prod_map_sort_eq Pps id
    simpa using h.symm
  rw [hP_prod, ← prod_map_sort_eq T2 (· - 1)]
  change _ ≤ (ps - 2) * (S.map (· - 1)).prod
  have hsplit : S = S.take s ++ S.drop s := (List.take_append_drop s S).symm
  conv_rhs => rw [hsplit, List.map_append, List.prod_append]
  have hfirst : Plist.prod ≤ ((S.take s).map (· - 1)).prod := by
    have htake_len : (S.take s).length = s := by rw [List.length_take]; omega
    apply list_prod_le_of_getElem (by rw [hP_len, List.length_map, htake_len])
    intro i
    simp only [List.getElem_map, List.getElem_take]
    have hp_mem : Plist[i] ∈ Pps := (Finset.mem_sort _).mp (List.getElem_mem i.isLt)
    have hp_le_ps : Plist[i] ≤ ps := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp_mem).1).2
    have hi_lt_S : i.1 < S.length := by have := i.isLt; omega
    have hq_mem : S[i.1]'hi_lt_S ∈ T2 := (Finset.mem_sort _).mp (List.getElem_mem hi_lt_S)
    have hq_gt_ps : ps < S[i.1]'hi_lt_S := (hT2 _ hq_mem).2
    omega
  have hrest : 2 ^ r ≤ ((S.drop s).map (· - 1)).prod := by
    have hdrop_len : (S.drop s).length = r - s := by rw [List.length_drop, hS_len]
    have h16_le : ∀ x ∈ (S.drop s).map (· - 1), 16 ≤ x := by
      intro x hx
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
      have hqT2 : q ∈ T2 := (Finset.mem_sort _).mp (List.mem_of_mem_drop hq)
      have := (hT2 q hqT2).2; omega
    have hprod_ge : ∀ l : List ℕ, (∀ x ∈ l, 16 ≤ x) → 16 ^ l.length ≤ l.prod := by
      intro l hl; induction l with
      | nil => simp
      | cons a t ih =>
        simp only [List.length_cons, List.prod_cons, pow_succ']
        exact Nat.mul_le_mul (hl a (by simp)) (ih fun x hx ↦ hl x (by simp [hx]))
    have h1 := hprod_ge ((S.drop s).map (· - 1)) h16_le
    rw [List.length_map, hdrop_len] at h1
    have hpow : 2 ^ r ≤ 16 ^ (r - s) := by
      have h16 : (16 : ℕ) = 2 ^ 4 := by norm_num
      rw [h16, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans hpow h1
  calc 3 * 2 ^ r * Plist.prod
      = 3 * (Plist.prod * 2 ^ r) := by ring
    _ ≤ (ps - 2) * (((S.take s).map (· - 1)).prod * ((S.drop s).map (· - 1)).prod) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul hfirst hrest)

/-- Decidable check that `L` contains the consecutive primes immediately following `p0`
(i.e. no prime lies strictly between `p0` and `L[0]` or between `L[i]` and `L[i+1]`). -/
private def checkNoPrimeInOpen (a b : ℕ) : Bool :=
  (List.range b).all fun m ↦ decide (m ≤ a) || !decide (Nat.Prime m)

private def checkPrimePrefix (p0 : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs => checkNoPrimeInOpen p0 x && checkPrimePrefix x xs

private lemma checkNoPrimeInOpen_sound {a b : ℕ} (h : checkNoPrimeInOpen a b = true)
    {q : ℕ} (hq : q.Prime) (haq : a < q) : b ≤ q := by
  by_contra hlt; push Not at hlt
  unfold checkNoPrimeInOpen at h
  rw [List.all_eq_true] at h
  have hm := h q (List.mem_range.mpr hlt)
  simp [hq, not_le.mpr haq] at hm

private lemma checkPrimePrefix_sound {p0 : ℕ} {L : List ℕ} (hL : checkPrimePrefix p0 L = true)
    {S : List ℕ} (hS_sorted : S.Pairwise (· < ·)) (hS_prime : ∀ q ∈ S, q.Prime ∧ p0 < q)
    (hLen : L.length ≤ S.length) :
    ∀ i : Fin L.length, L[i] ≤ S[i]'(lt_of_lt_of_le i.isLt hLen) := by
  induction L generalizing p0 S with
  | nil => intro i; exact Fin.elim0 i
  | cons x xs ih =>
    cases S with
    | nil => simp at hLen
    | cons y ys =>
      simp only [checkPrimePrefix, Bool.and_eq_true] at hL
      have hy := hS_prime y (by simp)
      have hxy : x ≤ y := checkNoPrimeInOpen_sound hL.1 hy.1 hy.2
      have hys_sorted : ys.Pairwise (· < ·) := (List.pairwise_cons.mp hS_sorted).2
      have hys_gt : ∀ q ∈ ys, q.Prime ∧ x < q := fun q hq ↦
        ⟨(hS_prime q (by simp [hq])).1, lt_of_le_of_lt hxy ((List.pairwise_cons.mp hS_sorted).1 q hq)⟩
      intro ⟨i, hi⟩
      cases i with
      | zero => exact hxy
      | succ j => exact ih hL.2 hys_sorted hys_gt (by simpa using hLen) ⟨j, by simpa using hi⟩

lemma cond318_small_primes {ps : ℕ} (hps : ps.Prime) (hps3 : 3 ≤ ps) (hps29 : ps ≤ 29)
    {T2 : Finset ℕ} (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    (hr : max 3 (Nat.primeCounting ps - 1) ≤ T2.card) :
    3 * 2 ^ T2.card * (∏ p ∈ (Finset.Icc 1 ps).filter Nat.Prime, p) ≤
      (ps - 2) * (∏ p ∈ T2, (p - 1)) := by
  have check_case : ∀ (k : ℕ) (L : List ℕ) (primorial : ℕ),
      L.length = k →
      k ≤ T2.card →
      (∏ p ∈ (Finset.Icc 1 ps).filter Nat.Prime, p) = primorial →
      checkPrimePrefix ps L = true →
      3 * 2 ^ k * primorial ≤ (ps - 2) * (L.map (· - 1)).prod →
      3 * 2 ^ T2.card * (∏ p ∈ (Finset.Icc 1 ps).filter Nat.Prime, p) ≤
        (ps - 2) * (∏ p ∈ T2, (p - 1)) := by
    intro k L primorial hLlen hk hprim hLpref hbase
    rw [hprim]
    have hS_sorted : (T2.sort (· ≤ ·)).Pairwise (· < ·) := by
      have h := Finset.pairwise_sort T2 (· ≤ ·)
      have hnd := T2.sort_nodup (· ≤ ·)
      rw [List.pairwise_iff_getElem] at h ⊢
      intro i j hi hj hij
      have hle := h i j hi hj hij
      have hne : (T2.sort (· ≤ ·))[i] ≠ (T2.sort (· ≤ ·))[j] :=
        fun heq ↦ (ne_of_lt hij) ((List.Nodup.getElem_inj_iff hnd).mp heq)
      omega
    have hbound := checkPrimePrefix_sound hLpref hS_sorted
      (fun q hq ↦ hT2 q ((Finset.mem_sort _).mp hq)) (by rw [Finset.length_sort]; omega)
    have hprod := prod_sub_one_ge_of_lower_list hps3 hT2 (by omega) hbound
    rw [hLlen] at hprod
    have hpow : 2 ^ T2.card = 2 ^ (T2.card - k) * 2 ^ k := by
      rw [← pow_add]; congr 1; omega
    calc 3 * 2 ^ T2.card * primorial
        = 2 ^ (T2.card - k) * (3 * 2 ^ k * primorial) := by rw [hpow]; ring
      _ ≤ 2 ^ (T2.card - k) * ((ps - 2) * (L.map (· - 1)).prod) :=
          Nat.mul_le_mul_left _ hbase
      _ = (ps - 2) * (2 ^ (T2.card - k) * (L.map (· - 1)).prod) := by ring
      _ ≤ (ps - 2) * (∏ p ∈ T2, (p - 1)) := Nat.mul_le_mul_left _ hprod
  have hps_cases : ps = 3 ∨ ps = 5 ∨ ps = 7 ∨ ps = 11 ∨ ps = 13 ∨ ps = 17 ∨ ps = 19 ∨ ps = 23 ∨ ps = 29 := by
    interval_cases ps <;> first
      | exact Or.inl rfl
      | exact Or.inr (Or.inl rfl)
      | exact Or.inr (Or.inr (Or.inl rfl))
      | exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))
      | (exfalso; exact absurd hps (by decide))
  rcases hps_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact check_case 3 [5, 7, 11] 6 rfl (by omega) (by decide) (by decide) (by decide)
  · exact check_case 3 [7, 11, 13] 30 rfl (by omega) (by decide) (by decide) (by decide)
  · exact check_case 3 [11, 13, 17] 210 rfl (by omega) (by decide) (by decide) (by decide)
  · have hpi11 : Nat.primeCounting 11 = 5 := by decide
    exact check_case 4 [13, 17, 19, 23] 2310 rfl (by omega) (by decide) (by decide) (by decide)
  · have hpi13 : Nat.primeCounting 13 = 6 := by decide
    exact check_case 5 [17, 19, 23, 29, 31] 30030 rfl (by omega) (by decide) (by decide) (by decide)
  · have hpi17 : Nat.primeCounting 17 = 7 := by decide
    exact check_case 6 [19, 23, 29, 31, 37, 41] 510510 rfl (by omega) (by decide) (by decide) (by decide)
  · have hpi19 : Nat.primeCounting 19 = 8 := by decide
    exact check_case 7 [23, 29, 31, 37, 41, 43, 47] 9699690 rfl (by omega) (by decide) (by decide) (by decide)
  · have hpi23 : Nat.primeCounting 23 = 9 := by decide
    exact check_case 8 [29, 31, 37, 41, 43, 47, 53, 59] 223092870 rfl (by omega) (by decide) (by decide) (by decide)
  · have hpi29 : Nat.primeCounting 29 = 10 := by decide
    exact check_case 9 [31, 37, 41, 43, 47, 53, 59, 61, 67] 6469693230 rfl (by omega) (by decide) (by decide) (by decide)

/-- Theorem 3 for ALL `ps ≥ 11` (combines `lemma2_phiSet` + `PrimeBounds` + `theorem3_of_318`). -/
theorem theorem3_ge_eleven {ps : ℕ} (hps : ps.Prime) (hps11 : 11 ≤ ps)
    {T1 T2 : Finset ℕ}
    (hT1 : ∀ p ∈ T1, p.Prime ∧ p < ps)
    (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    {u : ℚ} (hu : 0 ≤ u)
    (hu_lb : (∏ p ∈ T2, (p : ℚ)) / (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1), (p : ℚ)) ≤ u) :
    2 * (phiSet u (T1 ∪ T2)).card ≤ (phiSet (u * ps) (T1 ∪ T2)).card := by
  by_cases h31 : 31 ≤ ps
  · by_cases hr : 4 * Nat.primeCounting ps ≤ 3 * T2.card
    · have hT2_ne : T2.Nonempty := by
        have hpi31 : 11 ≤ Nat.primeCounting ps :=
          le_trans (by decide : 11 ≤ Nat.primeCounting 31) (Nat.monotone_primeCounting h31)
        exact Finset.card_pos.mp (by omega)
      exact theorem3_of_318 hps (by omega) hT1 hT2 hT2_ne hu hu_lb
        (cond318_large_ps h31 hT2 hr)
    · push Not at hr
      apply lemma2_phiSet hps (by omega) hT1 hT2 _ u hu
      intro q _ hqps
      have h3 := three_mul_primeCounting_le h31 hqps
      rw [mul_comm ps q] at h3
      have hmono : Nat.primeCounting ps ≤ Nat.primeCounting q := Nat.monotone_primeCounting hqps
      have hpi31 : 11 ≤ Nat.primeCounting ps :=
        le_trans (by decide : 11 ≤ Nat.primeCounting 31) (Nat.monotone_primeCounting h31)
      omega
  · push Not at h31
    have h29 : ps ≤ 29 := by
      have h30 : ps ≠ 30 := fun h ↦ by subst h; exact absurd hps (by decide)
      omega
    have hpi11 : 5 ≤ Nat.primeCounting ps :=
      le_trans (by decide : 5 ≤ Nat.primeCounting 11) (Nat.monotone_primeCounting hps11)
    by_cases hr : Nat.primeCounting ps - 1 ≤ T2.card
    · have hT2_ne : T2.Nonempty := Finset.card_pos.mp (by omega)
      exact theorem3_of_318 hps (by omega) hT1 hT2 hT2_ne hu hu_lb
        (cond318_small_primes hps (by omega) h29 hT2 (by omega))
    · push Not at hr
      apply lemma2_phiSet hps (by omega) hT1 hT2 _ u hu
      intro q _ hqps
      have h2 := two_mul_primeCounting_le hps11 (le_trans hps11 hqps)
      rw [mul_comm ps q] at h2
      have hmono : Nat.primeCounting ps ≤ Nat.primeCounting q := Nat.monotone_primeCounting hqps
      omega

end JSP000428
