import JSP000428.Lemma2

open Finset

namespace JSP000428

/-! ### Exact single-prime inclusion-exclusion and O(1) computable `phiList` -/

lemma phiSet_insert_prime {u : ℚ} (hu : 0 ≤ u) {q : ℕ} (hq : q.Prime)
    {T : Finset ℕ} (hT : ∀ p ∈ T, p.Prime) (hqT : q ∉ T) :
    (phiSet u T).card = (phiSet u (insert q T)).card + (phiSet (u / (q : ℚ)) T).card := by
  have hsplit := (Finset.card_filter_add_card_filter_not (s := phiSet u T) (p := (¬ q ∣ ·))).symm
  rw [hsplit]
  congr 1
  · congr 1
    ext x
    simp only [phiSet, Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hx, hxT⟩, hqx⟩
      refine ⟨hx, ?_⟩
      rintro p (rfl | hpT)
      · exact hqx
      · exact hxT p hpT
    · rintro ⟨hx, hxqT⟩
      exact ⟨⟨hx, fun p hpT ↦ hxqT p (Or.inr hpT)⟩, hxqT q (Or.inl rfl)⟩
  · have hbij : (phiSet u T).filter (fun x ↦ ¬ ¬ q ∣ x) =
        (phiSet (u / (q : ℚ)) T).image (q * ·) := by
      ext m
      simp only [Finset.mem_filter, not_not, Finset.mem_image, mem_phiSet_iff,
        floor_div_nat_eq hu hq.pos]
      constructor
      · rintro ⟨⟨hm1, hmfl, hmT⟩, ⟨k, rfl⟩⟩
        have hk1 : 1 ≤ k := Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, mul_zero] at hm1; omega
        have hkfl : k ≤ ⌊u⌋₊ / q := (Nat.le_div_iff_mul_le hq.pos).mpr (by rw [mul_comm]; exact hmfl)
        exact ⟨k, ⟨hk1, hkfl, fun p hpT hpk ↦ hmT p hpT (dvd_mul_of_dvd_right hpk q)⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkfl, hkT⟩, rfl⟩
        have hqk_le : q * k ≤ ⌊u⌋₊ := by
          have := (Nat.le_div_iff_mul_le hq.pos).mp hkfl; rw [mul_comm]; exact this
        refine ⟨⟨by nlinarith [hq.two_le], hqk_le, fun p hpT hpqk ↦ ?_⟩, dvd_mul_right q k⟩
        rcases (hT p hpT).dvd_mul.mp hpqk with hpq | hpk
        · have heq : p = q := (Nat.prime_dvd_prime_iff_eq (hT p hpT) hq).mp hpq
          exact hqT (heq ▸ hpT)
        · exact hkT p hpT hpk
    rw [hbij, Finset.card_image_of_injective _ (fun a b h ↦ Nat.eq_of_mul_eq_mul_left hq.pos h)]

/-- O(1)-time inclusion-exclusion computation of `|φ(n, L.toFinset)|` for a nodup list of primes `L`. -/
def phiList (n : ℕ) : List ℕ → ℤ
  | [] => (n : ℤ)
  | p :: ps => phiList n ps - phiList (n / p) ps

/-- O(1)-time computation of `g(ps, L, k) = |φ(k, L)| - 2 |φ(k / ps, L)|`. -/
def gList (ps : ℕ) (L : List ℕ) (k : ℕ) : ℤ :=
  phiList k L - 2 * phiList (k / ps) L

/-- Rational-argument `g(ps, T1, u) = |φ(u * ps, T1)| - 2 |φ(u, T1)|`. -/
noncomputable def gRat (ps : ℕ) (T1 : Finset ℕ) (u : ℚ) : ℚ :=
  ((phiSet (u * ps) T1).card : ℚ) - 2 * ((phiSet u T1).card : ℚ)

lemma phiList_eq_phiSet (n : ℕ) : ∀ (L : List ℕ), L.Nodup → (∀ p ∈ L, p.Prime) →
    phiList n L = ((phiSet (n : ℚ) L.toFinset).card : ℤ) := by
  intro L
  induction L generalizing n with
  | nil =>
    intro _ _
    simp [phiList, phiSet]
  | cons p ps ih =>
    intro hnd hpr
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hp_prime : p.Prime := hpr p (by simp)
    have hps_pr : ∀ q ∈ ps, q.Prime := fun q hq ↦ hpr q (by simp [hq])
    have hp_not_fin : p ∉ ps.toFinset := by simpa using hp_not
    have htofin : (p :: ps).toFinset = insert p ps.toFinset := by simp
    have hstep := phiSet_insert_prime (u := (n : ℚ)) (by positivity) hp_prime
      (fun q hq ↦ hps_pr q (List.mem_toFinset.mp hq)) hp_not_fin
    have hdiv_fl : phiSet ((n : ℚ) / (p : ℚ)) ps.toFinset = phiSet ((n / p : ℕ) : ℚ) ps.toFinset := by
      ext x
      simp only [mem_phiSet_iff, floor_div_nat_eq (u := (n : ℚ)) (by positivity) hp_prime.pos,
        Nat.floor_natCast]
    rw [phiList, ih n hps_nd hps_pr, ih (n / p) hps_nd hps_pr, htofin, ← hdiv_fl]
    have hstepZ : ((phiSet (n : ℚ) ps.toFinset).card : ℤ) =
        ((phiSet (n : ℚ) (insert p ps.toFinset)).card : ℤ) +
        ((phiSet ((n : ℚ) / (p : ℚ)) ps.toFinset).card : ℤ) := by exact_mod_cast hstep
    linarith

lemma phiSet_card_eq_phiList {u : ℚ} {L : List ℕ} (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) :
    ((phiSet u L.toFinset).card : ℤ) = phiList ⌊u⌋₊ L := by
  rw [phiList_eq_phiSet ⌊u⌋₊ L hnd hpr]
  have h : phiSet u L.toFinset = phiSet (⌊u⌋₊ : ℚ) L.toFinset := by
    ext x; simp only [mem_phiSet_iff, Nat.floor_natCast]
  rw [h]

lemma gRat_eq_gList {ps : ℕ} (hps : 0 < ps) {L : List ℕ} (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime)
    {u : ℚ} (hu : 0 ≤ u) :
    gRat ps L.toFinset u = (gList ps L ⌊u * ps⌋₊ : ℚ) := by
  unfold gRat gList
  have h1 := phiSet_card_eq_phiList (u := u * ps) hnd hpr
  have h2 := phiSet_card_eq_phiList (u := u) hnd hpr
  rw [floor_eq_floor_mul_div hu hps] at h2
  have h1Q : ((phiSet (u * ps) L.toFinset).card : ℚ) = (phiList ⌊u * ps⌋₊ L : ℚ) := by exact_mod_cast h1
  have h2Q : ((phiSet u L.toFinset).card : ℚ) = (phiList (⌊u * ps⌋₊ / ps) L : ℚ) := by exact_mod_cast h2
  rw [h1Q, h2Q]; push_cast; rfl

/-! ### Periodicity of `phiList` and `gList` -/

lemma phiList_add_mul_prod (L : List ℕ) (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) (N q : ℕ) :
    phiList (N + q * L.prod) L = phiList N L + (q : ℤ) * phiList L.prod L := by
  induction L generalizing N q with
  | nil => simp [phiList]
  | cons p ps ih =>
    obtain ⟨hp_not, hps_nd⟩ := List.nodup_cons.mp hnd
    have hp_pr : p.Prime := hpr p (by simp)
    have hps_pr : ∀ r ∈ ps, r.Prime := fun r hr ↦ hpr r (by simp [hr])
    have h1 : N + q * (p :: ps).prod = N + (q * p) * ps.prod := by
      simp only [List.prod_cons]; ring
    have h2 : (N + q * (p :: ps).prod) / p = N / p + q * ps.prod := by
      have : N + q * (p :: ps).prod = N + (q * ps.prod) * p := by
        simp only [List.prod_cons]; ring
      rw [this, Nat.add_mul_div_right _ _ hp_pr.pos]
    have h3 : (p :: ps).prod = 0 + p * ps.prod := by simp [List.prod_cons]
    have h4 : (p :: ps).prod / p = 0 + 1 * ps.prod := by
      simp only [List.prod_cons, zero_add, one_mul]
      exact Nat.mul_div_cancel_left _ hp_pr.pos
    have hphi0 : phiList 0 ps = 0 := by
      rw [phiList_eq_phiSet 0 ps hps_nd hps_pr]; simp [phiSet]
    simp only [phiList]
    rw [h2, h1, ih hps_nd hps_pr N (q * p), ih hps_nd hps_pr (N / p) q]
    rw [h4, h3, ih hps_nd hps_pr 0 p, ih hps_nd hps_pr 0 1, hphi0]
    push_cast; ring

lemma gList_add_mul_period {ps : ℕ} (hps : 2 ≤ ps) {L : List ℕ}
    (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) (k q : ℕ) :
    gList ps L (k + q * (ps * L.prod)) =
      gList ps L k + (q : ℤ) * (((ps : ℤ) - 2) * phiList L.prod L) := by
  have hps_pos : 0 < ps := by omega
  unfold gList
  have h1 : k + q * (ps * L.prod) = k + (q * ps) * L.prod := by ring
  have h2 : (k + q * (ps * L.prod)) / ps = k / ps + q * L.prod := by
    have : k + q * (ps * L.prod) = k + (q * L.prod) * ps := by ring
    rw [this, Nat.add_mul_div_right _ _ hps_pos]
  rw [h2, h1, phiList_add_mul_prod L hnd hpr k (q * ps), phiList_add_mul_prod L hnd hpr (k / ps) q]
  push_cast; ring

lemma phiList_nonneg (n : ℕ) {L : List ℕ} (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) :
    0 ≤ phiList n L := by
  rw [phiList_eq_phiSet n L hnd hpr]; exact Nat.cast_nonneg _

lemma gList_nonneg_of_period {ps : ℕ} (hps : 2 ≤ ps) {L : List ℕ}
    (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime)
    (hper : ∀ r : Fin (ps * L.prod), 0 ≤ gList ps L r.1) (k : ℕ) :
    0 ≤ gList ps L k := by
  have hM_pos : 0 < L.prod := List.prod_pos fun p hp ↦ (hpr p hp).pos
  have hP_pos : 0 < ps * L.prod := Nat.mul_pos (by omega) hM_pos
  have hdecomp : k = k % (ps * L.prod) + (k / (ps * L.prod)) * (ps * L.prod) := by
    have := Nat.mod_add_div k (ps * L.prod); linarith
  rw [hdecomp, gList_add_mul_period hps hnd hpr]
  have hrem := hper ⟨k % (ps * L.prod), Nat.mod_lt k hP_pos⟩
  have hps2 : (0 : ℤ) ≤ (ps : ℤ) - 2 := by omega
  have hcM : (0 : ℤ) ≤ phiList L.prod L := phiList_nonneg L.prod hnd hpr
  have hmul : (0 : ℤ) ≤ ((k / (ps * L.prod) : ℕ) : ℤ) * (((ps : ℤ) - 2) * phiList L.prod L) :=
    mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hps2 hcM)
  linarith

lemma gRat_bounds_of_period {ps : ℕ} (hps : 2 ≤ ps) {L : List ℕ}
    (hnd : L.Nodup) (hpr : ∀ p ∈ L, p.Prime) (lo hi : ℤ)
    (hper : ∀ r : Fin (ps * L.prod),
      lo ≤ (ps * L.prod : ℤ) * gList ps L r.1 - (((ps : ℤ) - 2) * phiList L.prod L) * (r.1 : ℤ) ∧
      (ps * L.prod : ℤ) * gList ps L r.1 - (((ps : ℤ) - 2) * phiList L.prod L) * (r.1 : ℤ) ≤ hi)
    {u : ℚ} (hu : 0 ≤ u) :
    (((lo - ((ps : ℤ) - 2) * phiList L.prod L) : ℤ) : ℚ) / (ps * L.prod : ℚ) ≤
      gRat ps L.toFinset u - (((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)) * u ∧
    gRat ps L.toFinset u - (((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)) * u ≤
      (hi : ℚ) / (ps * L.prod : ℚ) := by
  have hM_pos : 0 < L.prod := List.prod_pos fun p hp ↦ (hpr p hp).pos
  have hps_pos : 0 < ps := by omega
  have hP_pos : 0 < ps * L.prod := Nat.mul_pos hps_pos hM_pos
  have hP_Qpos : (0 : ℚ) < (ps * L.prod : ℚ) := by positivity
  set k := ⌊u * (ps : ℚ)⌋₊
  rw [gRat_eq_gList hps_pos hnd hpr hu]
  set r := k % (ps * L.prod)
  set q := k / (ps * L.prod)
  have hdecomp : k = r + q * (ps * L.prod) := by
    have := Nat.mod_add_div k (ps * L.prod); dsimp [r, q]; linarith
  have hper_k : lo ≤ (ps * L.prod : ℤ) * gList ps L k - (((ps : ℤ) - 2) * phiList L.prod L) * (k : ℤ) ∧
      (ps * L.prod : ℤ) * gList ps L k - (((ps : ℤ) - 2) * phiList L.prod L) * (k : ℤ) ≤ hi := by
    have hrem := hper ⟨r, Nat.mod_lt k hP_pos⟩
    have hgl := gList_add_mul_period hps hnd hpr r q
    rw [← hdecomp] at hgl
    have hident : (ps * L.prod : ℤ) * gList ps L k - (((ps : ℤ) - 2) * phiList L.prod L) * (k : ℤ) =
        (ps * L.prod : ℤ) * gList ps L r -
        (((ps : ℤ) - 2) * phiList L.prod L) * (r : ℤ) := by
      rw [hgl, hdecomp]
      push_cast; ring
    rw [hident]
    exact hrem
  have hk_le : (k : ℚ) ≤ u * (ps : ℚ) := Nat.floor_le (mul_nonneg hu (by positivity))
  have hk_lt : u * (ps : ℚ) < (k : ℚ) + 1 := Nat.lt_floor_add_one _
  have hloQ : (lo : ℚ) ≤ (ps * L.prod : ℚ) * (gList ps L k : ℚ) -
      (((ps : ℚ) - 2) * (phiList L.prod L : ℚ)) * (k : ℚ) := by
    have h := (Int.cast_le (R := ℚ)).mpr hper_k.1
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h
    exact h
  have hhiQ : (ps * L.prod : ℚ) * (gList ps L k : ℚ) -
      (((ps : ℚ) - 2) * (phiList L.prod L : ℚ)) * (k : ℚ) ≤ (hi : ℚ) := by
    have h := (Int.cast_le (R := ℚ)).mpr hper_k.2
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat] at h
    exact h
  have hident_u : ((gList ps L k : ℚ) - (((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)) * u) *
      (ps * L.prod : ℚ) =
      (ps * L.prod : ℚ) * (gList ps L k : ℚ) - (((ps : ℚ) - 2) * (phiList L.prod L : ℚ)) * (u * (ps : ℚ)) := by
    have hMQ : (L.prod : ℚ) ≠ 0 := by exact_mod_cast hM_pos.ne'
    field_simp [hMQ]
  have hslope_nn : (0 : ℚ) ≤ ((ps : ℚ) - 2) * (phiList L.prod L : ℚ) := by
    have hps2 : (0 : ℚ) ≤ (ps : ℚ) - 2 := by
      have h2ps : (2 : ℚ) ≤ ps := by exact_mod_cast hps
      linarith
    have hcM : (0 : ℚ) ≤ (phiList L.prod L : ℚ) := by exact_mod_cast phiList_nonneg L.prod hnd hpr
    exact mul_nonneg hps2 hcM
  constructor
  · rw [div_le_iff₀ hP_Qpos]
    change (((lo - ((ps : ℤ) - 2) * phiList L.prod L) : ℤ) : ℚ) ≤
      ((gList ps L k : ℚ) - (((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)) * u) * (ps * L.prod : ℚ)
    rw [hident_u]
    simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
    nlinarith [hloQ, hk_lt.le, hslope_nn]
  · rw [le_div_iff₀ hP_Qpos]
    change ((gList ps L k : ℚ) - (((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)) * u) *
      (ps * L.prod : ℚ) ≤ (hi : ℚ)
    rw [hident_u]
    nlinarith [hhiQ, hk_le, hslope_nn]

/-! ### Single- and two-prime inclusion-exclusion identities for `gRat` -/

lemma gRat_r1_eq {ps : ℕ} (T1 : Finset ℕ) (hT1 : ∀ p ∈ T1, p.Prime)
    {q : ℕ} (hq : q.Prime) (hqT1 : q ∉ T1) {u : ℚ} (hu : 0 ≤ u) :
    ((phiSet (u * ps) (T1 ∪ {q})).card : ℚ) - 2 * ((phiSet u (T1 ∪ {q})).card : ℚ) =
      gRat ps T1 u - gRat ps T1 (u / (q : ℚ)) := by
  have hunion : T1 ∪ {q} = insert q T1 := by rw [Finset.union_comm, Finset.singleton_union]
  rw [hunion]
  have h1 := phiSet_insert_prime (u := u) hu hq hT1 hqT1
  have h2 := phiSet_insert_prime (u := u * ps) (mul_nonneg hu (by positivity)) hq hT1 hqT1
  have h1Q : ((phiSet u T1).card : ℚ) = ((phiSet u (insert q T1)).card : ℚ) +
      ((phiSet (u / (q : ℚ)) T1).card : ℚ) := by exact_mod_cast h1
  have h2Q : ((phiSet (u * ps) T1).card : ℚ) = ((phiSet (u * ps) (insert q T1)).card : ℚ) +
      ((phiSet (u * ps / (q : ℚ)) T1).card : ℚ) := by exact_mod_cast h2
  have hdiv : u * (ps : ℚ) / (q : ℚ) = u / (q : ℚ) * (ps : ℚ) := by ring
  unfold gRat
  rw [hdiv] at h2Q
  linarith

lemma gRat_r2_eq {ps : ℕ} (T1 : Finset ℕ) (hT1 : ∀ p ∈ T1, p.Prime)
    {q1 q2 : ℕ} (hq1 : q1.Prime) (hq2 : q2.Prime) (hqne : q1 ≠ q2)
    (hq1T1 : q1 ∉ T1) (hq2T1 : q2 ∉ T1) {u : ℚ} (hu : 0 ≤ u) :
    ((phiSet (u * ps) (T1 ∪ {q1, q2})).card : ℚ) - 2 * ((phiSet u (T1 ∪ {q1, q2})).card : ℚ) =
      gRat ps T1 u - gRat ps T1 (u / (q1 : ℚ)) - gRat ps T1 (u / (q2 : ℚ)) +
        gRat ps T1 (u / ((q1 : ℚ) * (q2 : ℚ))) := by
  have hT1' : ∀ p ∈ insert q1 T1, p.Prime := fun p hp ↦ by
    rcases Finset.mem_insert.mp hp with rfl | h; exact hq1; exact hT1 p h
  have hq2_not : q2 ∉ insert q1 T1 := by
    intro h; rcases Finset.mem_insert.mp h with h1 | h2; exact hqne h1.symm; exact hq2T1 h2
  have hunion : T1 ∪ {q1, q2} = insert q2 (insert q1 T1) := by
    ext p; simp [or_left_comm]
  rw [hunion]
  have hA := phiSet_insert_prime (u := u) hu hq2 hT1' hq2_not
  have hB := phiSet_insert_prime (u := u * ps) (mul_nonneg hu (by positivity)) hq2 hT1' hq2_not
  have hC := phiSet_insert_prime (u := u) hu hq1 hT1 hq1T1
  have hD := phiSet_insert_prime (u := u * ps) (mul_nonneg hu (by positivity)) hq1 hT1 hq1T1
  have hE := phiSet_insert_prime (u := u / q2) (div_nonneg hu (by positivity)) hq1 hT1 hq1T1
  have hF := phiSet_insert_prime (u := u * ps / q2)
    (div_nonneg (mul_nonneg hu (by positivity)) (by positivity)) hq1 hT1 hq1T1
  have hAQ : ((phiSet u (insert q1 T1)).card : ℚ) =
      ((phiSet u (insert q2 (insert q1 T1))).card : ℚ) + ((phiSet (u / q2) (insert q1 T1)).card : ℚ) := by
    exact_mod_cast hA
  have hBQ : ((phiSet (u * ps) (insert q1 T1)).card : ℚ) =
      ((phiSet (u * ps) (insert q2 (insert q1 T1))).card : ℚ) +
      ((phiSet (u * ps / q2) (insert q1 T1)).card : ℚ) := by exact_mod_cast hB
  have hCQ : ((phiSet u T1).card : ℚ) =
      ((phiSet u (insert q1 T1)).card : ℚ) + ((phiSet (u / q1) T1).card : ℚ) := by exact_mod_cast hC
  have hDQ : ((phiSet (u * ps) T1).card : ℚ) =
      ((phiSet (u * ps) (insert q1 T1)).card : ℚ) + ((phiSet (u * ps / q1) T1).card : ℚ) := by
    exact_mod_cast hD
  have hEQ : ((phiSet (u / q2) T1).card : ℚ) =
      ((phiSet (u / q2) (insert q1 T1)).card : ℚ) + ((phiSet (u / q2 / q1) T1).card : ℚ) := by
    exact_mod_cast hE
  have hFQ : ((phiSet (u * ps / q2) T1).card : ℚ) =
      ((phiSet (u * ps / q2) (insert q1 T1)).card : ℚ) + ((phiSet (u * ps / q2 / q1) T1).card : ℚ) := by
    exact_mod_cast hF
  have hd1 : u * (ps : ℚ) / (q1 : ℚ) = u / (q1 : ℚ) * (ps : ℚ) := by ring
  have hd2 : u * (ps : ℚ) / (q2 : ℚ) = u / (q2 : ℚ) * (ps : ℚ) := by ring
  have hd3 : u / (q2 : ℚ) / (q1 : ℚ) = u / ((q1 : ℚ) * (q2 : ℚ)) := by ring
  have hd4 : u * (ps : ℚ) / (q2 : ℚ) / (q1 : ℚ) = u / ((q1 : ℚ) * (q2 : ℚ)) * (ps : ℚ) := by ring
  unfold gRat
  rw [hd1] at hDQ
  rw [hd2] at hBQ
  rw [hd4, hd2] at hFQ
  rw [hd3] at hEQ
  linarith

/-! ### Fast depth-8 binary divide-and-conquer decidable checkers (1 ms kernel evaluation!) -/

/-- Check `f m = true` for all `m ∈ [lo, lo + 2^d)` with recursion depth `d` (at most 8!). -/
private def allPow2 (f : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => f lo
  | d + 1, lo => allPow2 f d lo && allPow2 f d (lo + 2 ^ d)

private lemma allPow2_sound {f : ℕ → Bool} {d lo : ℕ} (h : allPow2 f d lo = true) :
    ∀ m, lo ≤ m → m < lo + 2 ^ d → f m = true := by
  induction d generalizing lo with
  | zero =>
    intro m h1 h2
    have hm : m = lo := by omega
    subst hm; exact h
  | succ d ih =>
    simp only [allPow2, Bool.and_eq_true] at h
    intro m h1 h2
    by_cases hmid : m < lo + 2 ^ d
    · exact ih h.1 m h1 hmid
    · have hpow : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by ring
      exact ih h.2 m (by omega) (by omega)

private def checkR0 (ps : ℕ) (L : List ℕ) : Bool :=
  allPow2 (fun r ↦ decide (ps * L.prod ≤ r) || decide (0 ≤ gList ps L r)) 8 0

private def checkPer (ps : ℕ) (L : List ℕ) (lo hi : ℤ) : Bool :=
  let M := L.prod
  let cM := phiList M L
  allPow2 (fun r ↦
    decide (ps * M ≤ r) ||
    (let v := (ps * M : ℤ) * gList ps L r - (((ps : ℤ) - 2) * cM) * (r : ℤ)
     decide (lo ≤ v) && decide (v ≤ hi))) 8 0

private def checkR1 (ps : ℕ) (L : List ℕ) (q1_min K : ℕ) : Bool :=
  allPow2 (fun k ↦
    decide (K ≤ k) ||
    allPow2 (fun m ↦ decide (k / q1_min < m) || decide (gList ps L m ≤ gList ps L k)) 4 0) 7 0

private def checkR2_7 (L : List ℕ) : Bool :=
  allPow2 (fun k ↦
    decide (77 ≤ k) ||
    allPow2 (fun m1 ↦ decide (k / 11 < m1) ||
      allPow2 (fun m2 ↦ decide (k / 13 < m2) ||
        decide (gList 7 L m1 + gList 7 L m2 ≤ gList 7 L k)) 3 0) 3 0) 7 0

private lemma checkR0_sound {ps : ℕ} {L : List ℕ} (hbound : ps * L.prod ≤ 256)
    (h : checkR0 ps L = true) :
    ∀ r : Fin (ps * L.prod), 0 ≤ gList ps L r.1 := by
  intro ⟨r, hr⟩
  have h1 := allPow2_sound h r (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_le.mpr hr, false_or] at h1
  exact h1

private lemma checkPer_sound {ps : ℕ} {L : List ℕ} {lo hi : ℤ} (hbound : ps * L.prod ≤ 256)
    (h : checkPer ps L lo hi = true) :
    ∀ r : Fin (ps * L.prod),
      lo ≤ (ps * L.prod : ℤ) * gList ps L r.1 - (((ps : ℤ) - 2) * phiList L.prod L) * (r.1 : ℤ) ∧
      (ps * L.prod : ℤ) * gList ps L r.1 - (((ps : ℤ) - 2) * phiList L.prod L) * (r.1 : ℤ) ≤ hi := by
  intro ⟨r, hr⟩
  have h1 := allPow2_sound h r (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, not_le.mpr hr, false_or] at h1
  exact h1

private lemma checkR1_sound {ps : ℕ} {L : List ℕ} {q1_min K : ℕ}
    (hK : K ≤ 128) (hM : K / q1_min < 16) (h : checkR1 ps L q1_min K = true) :
    ∀ k < K, ∀ m ≤ k / q1_min, gList ps L m ≤ gList ps L k := by
  intro k hk m hm
  have h1 := allPow2_sound h k (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_le.mpr hk, false_or] at h1
  have hm_lt : m < 0 + 2 ^ 4 := by
    have : k / q1_min ≤ K / q1_min := Nat.div_le_div_right hk.le
    omega
  have h2 := allPow2_sound h1 m (Nat.zero_le _) hm_lt
  simp [not_lt.mpr hm] at h2
  exact h2

private lemma checkR2_7_sound {L : List ℕ} (h : checkR2_7 L = true) :
    ∀ k < 77, ∀ m1 ≤ k / 11, ∀ m2 ≤ k / 13, gList 7 L m1 + gList 7 L m2 ≤ gList 7 L k := by
  intro k hk m1 hm1 m2 hm2
  have h1 := allPow2_sound h k (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_le.mpr hk, false_or] at h1
  have h2 := allPow2_sound h1 m1 (Nat.zero_le _) (by omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_lt.mpr hm1, false_or] at h2
  have h3 := allPow2_sound h2 m2 (Nat.zero_le _) (by omega)
  simp [not_lt.mpr hm2] at h3
  exact h3

/-! ### Uniform small-prime theorem for `ps ∈ {3, 5, 7}` and `T2.card ≤ 2` -/

lemma small_ps_case {ps : ℕ} (hps : ps.Prime) (hps3 : 3 ≤ ps)
    (L : List ℕ) (hnd : L.Nodup) (hL : ∀ p ∈ L, p.Prime ∧ p < ps)
    (q1_min K : ℕ)
    (hq1_min : ps < q1_min)
    (hmin_primes : ∀ q : ℕ, q.Prime → ps < q → q1_min ≤ q)
    (hPbound : ps * L.prod ≤ 256) (hKbound : K ≤ 128) (hMbound : K / q1_min < 16)
    (lo hi : ℤ)
    (hok0 : checkR0 ps L = true)
    (hper : checkPer ps L lo hi = true)
    (hok1 : checkR1 ps L q1_min K = true)
    (hm1 : 0 ≤ (((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)) * ((K : ℚ) / (ps : ℚ)) *
        (1 - 1 / (q1_min : ℚ)) +
        (((lo - ((ps : ℤ) - 2) * phiList L.prod L) : ℤ) : ℚ) / (ps * L.prod : ℚ) -
        (hi : ℚ) / (ps * L.prod : ℚ))
    (hr2 : ∀ (q1 q2 : ℕ) (u : ℚ), q1.Prime → q2.Prime → ps < q1 → q1 < q2 → 0 ≤ u →
      ((q1 : ℚ) * (q2 : ℚ)) / (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ L.toFinset), (p : ℚ)) ≤ u →
      0 ≤ gRat ps L.toFinset u - gRat ps L.toFinset (u / (q1 : ℚ)) - gRat ps L.toFinset (u / (q2 : ℚ)) +
        gRat ps L.toFinset (u / ((q1 : ℚ) * (q2 : ℚ))))
    {T2 : Finset ℕ} (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p) (hcard : T2.card ≤ 2)
    {u : ℚ} (hu : 0 ≤ u)
    (hu_lb : (∏ p ∈ T2, (p : ℚ)) / (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ L.toFinset), (p : ℚ)) ≤ u) :
    2 * (phiSet u (L.toFinset ∪ T2)).card ≤ (phiSet (u * ps) (L.toFinset ∪ T2)).card := by
  have hLpr : ∀ p ∈ L, p.Prime := fun p hp ↦ (hL p hp).1
  have hT1p : ∀ p ∈ L.toFinset, p.Prime := fun p hp ↦ hLpr p (List.mem_toFinset.mp hp)
  have hps_pos : 0 < ps := hps.pos
  interval_cases hc : T2.card
  · rw [Finset.card_eq_zero.mp hc, Finset.union_empty]
    have hnonneg : (0 : ℚ) ≤ gRat ps L.toFinset u := by
      rw [gRat_eq_gList hps_pos hnd hLpr hu]
      exact_mod_cast gList_nonneg_of_period (by omega) hnd hLpr (checkR0_sound hPbound hok0) ⌊u * ps⌋₊
    unfold gRat at hnonneg
    have hQ : (2 * (phiSet u L.toFinset).card : ℚ) ≤ ((phiSet (u * ps) L.toFinset).card : ℚ) := by linarith
    exact_mod_cast hQ
  · obtain ⟨q, rfl⟩ := Finset.card_eq_one.mp hc
    have hq_pr : q.Prime := (hT2 q (Finset.mem_singleton_self q)).1
    have hq_gt : ps < q := (hT2 q (Finset.mem_singleton_self q)).2
    have hq_ge : q1_min ≤ q := hmin_primes q hq_pr hq_gt
    have hqT1 : q ∉ L.toFinset := fun h ↦ by have := (hL q (List.mem_toFinset.mp h)).2; omega
    have hdiff := gRat_r1_eq (ps := ps) L.toFinset hT1p hq_pr hqT1 hu
    suffices h0 : (0 : ℚ) ≤ gRat ps L.toFinset u - gRat ps L.toFinset (u / (q : ℚ)) by
      have hQ : (2 * (phiSet u (L.toFinset ∪ {q})).card : ℚ) ≤
          ((phiSet (u * ps) (L.toFinset ∪ {q})).card : ℚ) := by linarith
      exact_mod_cast hQ
    set k := ⌊u * (ps : ℚ)⌋₊
    by_cases hk : k < K
    · rw [gRat_eq_gList hps_pos hnd hLpr hu,
          gRat_eq_gList hps_pos hnd hLpr (div_nonneg hu (by positivity))]
      have hdiv_fl : ⌊u / (q : ℚ) * (ps : ℚ)⌋₊ = k / q := by
        have heq : u / (q : ℚ) * (ps : ℚ) = u * (ps : ℚ) / (q : ℚ) := by ring
        rw [heq, floor_div_nat_eq (mul_nonneg hu (by positivity)) hq_pr.pos]
      rw [hdiv_fl]
      have hle_m : k / q ≤ k / q1_min := Nat.div_le_div_left hq_ge (by omega)
      have hok := checkR1_sound hKbound hMbound hok1 k hk (k / q) hle_m
      have hQ : (gList ps L (k / q) : ℚ) ≤ (gList ps L k : ℚ) := by exact_mod_cast hok
      linarith
    · push Not at hk
      have hu_ge_K : (K : ℚ) / (ps : ℚ) ≤ u := by
        rw [div_le_iff₀ (by positivity)]
        exact le_trans (by exact_mod_cast hk) (Nat.floor_le (mul_nonneg hu (by positivity)))
      obtain ⟨hlo_u, _⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi (checkPer_sound hPbound hper) (u := u) hu
      obtain ⟨_, hhi_uq⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi (checkPer_sound hPbound hper)
        (u := u / (q : ℚ)) (div_nonneg hu (by positivity))
      set c := ((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)
      have hc_nn : 0 ≤ c := by
        have hps2 : (0 : ℚ) ≤ (ps : ℚ) - 2 := by
          have h2ps : (2 : ℚ) ≤ ps := by exact_mod_cast (by omega : 2 ≤ ps)
          linarith
        have hcM : (0 : ℚ) ≤ (phiList L.prod L : ℚ) := by exact_mod_cast phiList_nonneg L.prod hnd hLpr
        have hM_pos : (0 : ℚ) ≤ (L.prod : ℚ) := Nat.cast_nonneg _
        exact div_nonneg (mul_nonneg hps2 hcM) hM_pos
      have hq1_pos : (0 : ℚ) < q1_min := by exact_mod_cast (by omega : 0 < q1_min)
      have hq_inv : (1 : ℚ) / (q : ℚ) ≤ 1 / (q1_min : ℚ) :=
        one_div_le_one_div_of_le hq1_pos (by exact_mod_cast hq_ge)
      have h1sub_ge : (0 : ℚ) ≤ 1 - 1 / (q1_min : ℚ) := by
        have h1 : (1 : ℚ) ≤ q1_min := by exact_mod_cast (by omega : 1 ≤ q1_min)
        have : (1 : ℚ) / q1_min ≤ 1 := (div_le_one hq1_pos).mpr h1
        linarith
      have hmain : c * ((K : ℚ) / (ps : ℚ)) * (1 - 1 / (q1_min : ℚ)) ≤ c * u - c * (u / (q : ℚ)) := by
        have h1 : c * u - c * (u / (q : ℚ)) = c * u * (1 - 1 / (q : ℚ)) := by ring
        rw [h1]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hu_ge_K hc_nn) (by linarith) h1sub_ge (mul_nonneg hc_nn hu)
      linarith
  · obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hc
    have ha_pr : a.Prime := (hT2 a (by simp)).1
    have hb_pr : b.Prime := (hT2 b (by simp)).1
    have ha_gt : ps < a := (hT2 a (by simp)).2
    have hb_gt : ps < b := (hT2 b (by simp)).2
    have hordered : ∃ q1 q2, q1.Prime ∧ q2.Prime ∧ ps < q1 ∧ q1 < q2 ∧ ({a, b} : Finset ℕ) = {q1, q2} := by
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨a, b, ha_pr, hb_pr, ha_gt, hlt, rfl⟩
      · exact ⟨b, a, hb_pr, ha_pr, hb_gt, hgt, Finset.pair_comm a b⟩
    obtain ⟨q1, q2, hq1, hq2, hq1_gt, hq12, hpair⟩ := hordered
    rw [hpair] at hu_lb ⊢
    have hq1T1 : q1 ∉ L.toFinset := fun h ↦ by have := (hL q1 (List.mem_toFinset.mp h)).2; omega
    have hq2T1 : q2 ∉ L.toFinset := fun h ↦ by have := (hL q2 (List.mem_toFinset.mp h)).2; omega
    have hdiff := gRat_r2_eq (ps := ps) L.toFinset hT1p hq1 hq2 (ne_of_lt hq12) hq1T1 hq2T1 hu
    have hprod2 : ∏ p ∈ ({q1, q2} : Finset ℕ), (p : ℚ) = (q1 : ℚ) * (q2 : ℚ) := by
      rw [Finset.prod_pair (ne_of_lt hq12)]
    rw [hprod2] at hu_lb
    have h0 := hr2 q1 q2 u hq1 hq2 hq1_gt hq12 hu hu_lb
    have hQ : (2 * (phiSet u (L.toFinset ∪ {q1, q2})).card : ℚ) ≤
        ((phiSet (u * ps) (L.toFinset ∪ {q1, q2})).card : ℚ) := by linarith
    exact_mod_cast hQ

lemma hr2_from_margin {ps : ℕ} (hps3 : 3 ≤ ps)
    (L : List ℕ) (hnd : L.Nodup) (hL : ∀ p ∈ L, p.Prime ∧ p < ps)
    (q1_min q2_min : ℕ) (hq1_min : ps < q1_min) (hq2_min : q1_min < q2_min)
    (hmin_primes : ∀ q : ℕ, q.Prime → ps < q → q1_min ≤ q)
    (hmin_second : ∀ q1 q2 : ℕ, q1.Prime → q2.Prime → ps < q1 → q1 < q2 → q2_min ≤ q2)
    (lo hi : ℤ) (P3 : ℕ)
    (hPbound : ps * L.prod ≤ 256)
    (hP3 : ∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ L.toFinset), p = P3)
    (hper : checkPer ps L lo hi = true)
    (hm2 : 0 ≤ (((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)) *
        (((q1_min - 1 : ℕ) : ℚ) * ((q2_min - 1 : ℕ) : ℚ) / (P3 : ℚ)) +
        2 * ((((lo - ((ps : ℤ) - 2) * phiList L.prod L) : ℤ) : ℚ) / (ps * L.prod : ℚ) -
          (hi : ℚ) / (ps * L.prod : ℚ)))
    (q1 q2 : ℕ) (u : ℚ) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_gt : ps < q1) (hq12 : q1 < q2)
    (hu : 0 ≤ u)
    (hu_lb : ((q1 : ℚ) * (q2 : ℚ)) / (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ L.toFinset), (p : ℚ)) ≤ u) :
    0 ≤ gRat ps L.toFinset u - gRat ps L.toFinset (u / (q1 : ℚ)) - gRat ps L.toFinset (u / (q2 : ℚ)) +
      gRat ps L.toFinset (u / ((q1 : ℚ) * (q2 : ℚ))) := by
  have hLpr : ∀ p ∈ L, p.Prime := fun p hp ↦ (hL p hp).1
  have hper' := checkPer_sound hPbound hper
  obtain ⟨hlo1, _⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi hper' (u := u) hu
  obtain ⟨_, hhi1⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi hper'
    (u := u / (q1 : ℚ)) (div_nonneg hu (by positivity))
  obtain ⟨_, hhi2⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi hper'
    (u := u / (q2 : ℚ)) (div_nonneg hu (by positivity))
  obtain ⟨hlo2, _⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi hper'
    (u := u / ((q1 : ℚ) * (q2 : ℚ))) (div_nonneg hu (by positivity))
  set c := ((ps : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)
  have hP3_cast : (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ L.toFinset), (p : ℚ)) = (P3 : ℚ) := by
    rw [← Nat.cast_prod, hP3]
  rw [hP3_cast] at hu_lb
  have hP3_pos : (0 : ℚ) < P3 := by
    have : 0 < ∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ L.toFinset), p :=
      Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
    rw [hP3] at this; exact_mod_cast this
  have hq1_ge : q1_min ≤ q1 := hmin_primes q1 hq1 hq1_gt
  have hq2_ge : q2_min ≤ q2 := hmin_second q1 q2 hq1 hq2 hq1_gt hq12
  have hc_nn : 0 ≤ c := by
    have hps2 : (0 : ℚ) ≤ (ps : ℚ) - 2 := by
      have h2ps : (2 : ℚ) ≤ ps := by exact_mod_cast (by omega : 2 ≤ ps)
      linarith
    have hcM : (0 : ℚ) ≤ (phiList L.prod L : ℚ) := by exact_mod_cast phiList_nonneg L.prod hnd hLpr
    exact div_nonneg (mul_nonneg hps2 hcM) (Nat.cast_nonneg _)
  have hmain_eq : c * u - c * (u / (q1 : ℚ)) - c * (u / (q2 : ℚ)) + c * (u / ((q1 : ℚ) * (q2 : ℚ))) =
      c * (u * ((1 - 1 / (q1 : ℚ)) * (1 - 1 / (q2 : ℚ)))) := by ring
  have hprod_lb : (((q1_min - 1 : ℕ) : ℚ) * ((q2_min - 1 : ℕ) : ℚ)) / (P3 : ℚ) ≤
      u * ((1 - 1 / (q1 : ℚ)) * (1 - 1 / (q2 : ℚ))) := by
    have hq1_pos : (0 : ℚ) < q1 := by exact_mod_cast hq1.pos
    have hq2_pos : (0 : ℚ) < q2 := by exact_mod_cast hq2.pos
    have hfactor : ((q1 : ℚ) * (q2 : ℚ)) / (P3 : ℚ) * ((1 - 1 / (q1 : ℚ)) * (1 - 1 / (q2 : ℚ))) =
        (((q1 : ℚ) - 1) * ((q2 : ℚ) - 1)) / (P3 : ℚ) := by
      field_simp [hq1_pos.ne', hq2_pos.ne', hP3_pos.ne']
    have h1sub_nn : 0 ≤ (1 - 1 / (q1 : ℚ)) * (1 - 1 / (q2 : ℚ)) := by
      have h1 : (1 : ℚ) / q1 ≤ 1 := (div_le_one hq1_pos).mpr (by exact_mod_cast hq1.one_lt.le)
      have h2 : (1 : ℚ) / q2 ≤ 1 := (div_le_one hq2_pos).mpr (by exact_mod_cast hq2.one_lt.le)
      nlinarith
    have hstep1 : (((q1 : ℚ) - 1) * ((q2 : ℚ) - 1)) / (P3 : ℚ) ≤
        u * ((1 - 1 / (q1 : ℚ)) * (1 - 1 / (q2 : ℚ))) := by
      rw [← hfactor]; exact mul_le_mul_of_nonneg_right hu_lb h1sub_nn
    have hstep2 : (((q1_min - 1 : ℕ) : ℚ) * ((q2_min - 1 : ℕ) : ℚ)) / (P3 : ℚ) ≤
        (((q1 : ℚ) - 1) * ((q2 : ℚ) - 1)) / (P3 : ℚ) := by
      apply div_le_div_of_nonneg_right _ hP3_pos.le
      have h1 : ((q1_min - 1 : ℕ) : ℚ) ≤ (q1 : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q1_min), Nat.cast_one]
        have hq1q : (q1_min : ℚ) ≤ q1 := by exact_mod_cast hq1_ge
        linarith
      have h2 : ((q2_min - 1 : ℕ) : ℚ) ≤ (q2 : ℚ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ q2_min), Nat.cast_one]
        have hq2q : (q2_min : ℚ) ≤ q2 := by exact_mod_cast hq2_ge
        linarith
      exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (le_trans (Nat.cast_nonneg _) h1)
    exact le_trans hstep2 hstep1
  have hmain_lb : c * ((((q1_min - 1 : ℕ) : ℚ) * ((q2_min - 1 : ℕ) : ℚ)) / (P3 : ℚ)) ≤
      c * u - c * (u / (q1 : ℚ)) - c * (u / (q2 : ℚ)) + c * (u / ((q1 : ℚ) * (q2 : ℚ))) := by
    rw [hmain_eq]; exact mul_le_mul_of_nonneg_left hprod_lb hc_nn
  linarith

lemma hr2_ps7 (L : List ℕ) (hnd : L.Nodup) (hL : ∀ p ∈ L, p.Prime ∧ p < 7)
    (hPbound : 7 * L.prod ≤ 256)
    (lo hi : ℤ)
    (hper : checkPer 7 L lo hi = true)
    (hok2 : checkR2_7 L = true)
    (hm2_11 : 0 ≤ (((7 : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)) * 11 * (10 / 11 : ℚ) * (12 / 13 : ℚ) +
        2 * ((((lo - ((7 : ℤ) - 2) * phiList L.prod L) : ℤ) : ℚ) / (7 * L.prod : ℚ) -
          (hi : ℚ) / (7 * L.prod : ℚ)))
    (q1 q2 : ℕ) (u : ℚ) (hq1 : q1.Prime) (hq2 : q2.Prime) (hq1_gt : 7 < q1) (hq12 : q1 < q2)
    (hu : 0 ≤ u)
    (_hu_lb : ((q1 : ℚ) * (q2 : ℚ)) / (∏ p ∈ ((Finset.Icc 1 7).filter Nat.Prime \ L.toFinset), (p : ℚ)) ≤ u) :
    0 ≤ gRat 7 L.toFinset u - gRat 7 L.toFinset (u / (q1 : ℚ)) - gRat 7 L.toFinset (u / (q2 : ℚ)) +
      gRat 7 L.toFinset (u / ((q1 : ℚ) * (q2 : ℚ))) := by
  have hLpr : ∀ p ∈ L, p.Prime := fun p hp ↦ (hL p hp).1
  have hq1_ge : 11 ≤ q1 := by
    by_contra hlt; push Not at hlt
    interval_cases q1 <;> exact absurd hq1 (by decide)
  have hq2_ge : 13 ≤ q2 := by
    by_contra hlt; push Not at hlt
    have : 12 ≤ q2 := by omega
    interval_cases q2; exact absurd hq2 (by decide)
  set k := ⌊u * (7 : ℚ)⌋₊
  by_cases hk : k < 77
  · rw [gRat_eq_gList (by omega) hnd hLpr hu,
        gRat_eq_gList (by omega) hnd hLpr (div_nonneg hu (by positivity)),
        gRat_eq_gList (by omega) hnd hLpr (div_nonneg hu (by positivity)),
        gRat_eq_gList (by omega) hnd hLpr (div_nonneg hu (by positivity))]
    have hf1 : ⌊u / (q1 : ℚ) * ((7 : ℕ) : ℚ)⌋₊ = k / q1 := by
      have : u / (q1 : ℚ) * ((7 : ℕ) : ℚ) = u * (7 : ℚ) / (q1 : ℚ) := by norm_num; ring
      rw [this, floor_div_nat_eq (mul_nonneg hu (by positivity)) hq1.pos]
    have hf2 : ⌊u / (q2 : ℚ) * ((7 : ℕ) : ℚ)⌋₊ = k / q2 := by
      have : u / (q2 : ℚ) * ((7 : ℕ) : ℚ) = u * (7 : ℚ) / (q2 : ℚ) := by norm_num; ring
      rw [this, floor_div_nat_eq (mul_nonneg hu (by positivity)) hq2.pos]
    have hf12 : ⌊u / ((q1 : ℚ) * (q2 : ℚ)) * ((7 : ℕ) : ℚ)⌋₊ = 0 := by
      have : u / ((q1 : ℚ) * (q2 : ℚ)) * ((7 : ℕ) : ℚ) = u * (7 : ℚ) / ((q1 * q2 : ℕ) : ℚ) := by
        push_cast; ring
      rw [this, floor_div_nat_eq (mul_nonneg hu (by positivity)) (Nat.mul_pos hq1.pos hq2.pos)]
      have hmul : 143 ≤ q1 * q2 := by nlinarith
      exact Nat.div_eq_of_lt (by omega)
    have hf0 : ⌊u * ((7 : ℕ) : ℚ)⌋₊ = k := by norm_num; rfl
    rw [hf0, hf1, hf2, hf12]
    have hg0 : gList 7 L 0 = 0 := by
      have hphi0 : phiList 0 L = 0 := by rw [phiList_eq_phiSet 0 L hnd hLpr]; simp [phiSet]
      simp [gList, hphi0]
    rw [hg0]
    have hm1 : k / q1 ≤ k / 11 := Nat.div_le_div_left hq1_ge (by omega)
    have hm2 : k / q2 ≤ k / 13 := Nat.div_le_div_left hq2_ge (by omega)
    have hok := checkR2_7_sound hok2 k hk (k / q1) hm1 (k / q2) hm2
    have hQ : (gList 7 L (k / q1) : ℚ) + (gList 7 L (k / q2) : ℚ) ≤ (gList 7 L k : ℚ) := by
      exact_mod_cast hok
    linarith
  · push Not at hk
    have hu_ge11 : (11 : ℚ) ≤ u := by
      have h1 : (77 : ℚ) ≤ u * 7 := le_trans (by exact_mod_cast hk) (Nat.floor_le (mul_nonneg hu (by positivity)))
      linarith
    have hper' := checkPer_sound hPbound hper
    obtain ⟨hlo1, _⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi hper' (u := u) hu
    obtain ⟨_, hhi1⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi hper'
      (u := u / (q1 : ℚ)) (div_nonneg hu (by positivity))
    obtain ⟨_, hhi2⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi hper'
      (u := u / (q2 : ℚ)) (div_nonneg hu (by positivity))
    obtain ⟨hlo2, _⟩ := gRat_bounds_of_period (by omega) hnd hLpr lo hi hper'
      (u := u / ((q1 : ℚ) * (q2 : ℚ))) (div_nonneg hu (by positivity))
    simp only [Nat.cast_ofNat] at hlo1 hhi1 hhi2 hlo2
    set c := ((7 : ℚ) - 2) * (phiList L.prod L : ℚ) / (L.prod : ℚ)
    have hc_nn : 0 ≤ c := by
      have hcM : (0 : ℚ) ≤ (phiList L.prod L : ℚ) := by exact_mod_cast phiList_nonneg L.prod hnd hLpr
      exact div_nonneg (mul_nonneg (by norm_num) hcM) (Nat.cast_nonneg _)
    have h1 : (10 / 11 : ℚ) ≤ 1 - 1 / (q1 : ℚ) := by
      have hq1q : (11 : ℚ) ≤ (q1 : ℚ) := by exact_mod_cast hq1_ge
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 11) hq1q
      linarith
    have h2 : (12 / 13 : ℚ) ≤ 1 - 1 / (q2 : ℚ) := by
      have hq2q : (13 : ℚ) ≤ (q2 : ℚ) := by exact_mod_cast hq2_ge
      have := one_div_le_one_div_of_le (by norm_num : (0 : ℚ) < 13) hq2q
      linarith
    have hmain : c * 11 * (10 / 11 : ℚ) * (12 / 13 : ℚ) ≤
        c * u - c * (u / (q1 : ℚ)) - c * (u / (q2 : ℚ)) + c * (u / ((q1 : ℚ) * (q2 : ℚ))) := by
      have heq : c * u - c * (u / (q1 : ℚ)) - c * (u / (q2 : ℚ)) + c * (u / ((q1 : ℚ) * (q2 : ℚ))) =
          c * u * (1 - 1 / (q1 : ℚ)) * (1 - 1 / (q2 : ℚ)) := by ring
      rw [heq]
      have ha : c * 11 ≤ c * u := mul_le_mul_of_nonneg_left hu_ge11 hc_nn
      have hb : c * 11 * (10 / 11 : ℚ) ≤ c * u * (1 - 1 / (q1 : ℚ)) :=
        mul_le_mul ha h1 (by norm_num) (mul_nonneg hc_nn hu)
      exact mul_le_mul hb h2 (by norm_num) (mul_nonneg (mul_nonneg hc_nn hu) (by linarith))
    linarith

/-- Theorem 3 for ALL `ps ∈ {3, 5, 7}` and `T2.card ≤ 2` (14 instant O(1) `decide` checks!). -/
theorem theorem3_small_ps {ps : ℕ} (hps : ps.Prime) (hps3 : 3 ≤ ps) (hps7 : ps ≤ 7)
    {T1 T2 : Finset ℕ}
    (hT1 : ∀ p ∈ T1, p.Prime ∧ p < ps)
    (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    (hcard : T2.card ≤ 2)
    {u : ℚ} (hu : 0 ≤ u)
    (hu_lb : (∏ p ∈ T2, (p : ℚ)) / (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1), (p : ℚ)) ≤ u) :
    2 * (phiSet u (T1 ∪ T2)).card ≤ (phiSet (u * ps) (T1 ∪ T2)).card := by
  have hps_cases : ps = 3 ∨ ps = 5 ∨ ps = 7 := by
    interval_cases ps <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; exact absurd hps (by decide))
  have hmin3_1 : ∀ q : ℕ, q.Prime → 3 < q → 5 ≤ q := fun q hq h ↦ by
    by_contra hlt; push Not at hlt; interval_cases q; exact absurd hq (by decide)
  have hmin3_2 : ∀ q1 q2 : ℕ, q1.Prime → q2.Prime → 3 < q1 → q1 < q2 → 7 ≤ q2 := fun q1 q2 hq1 hq2 h1 h12 ↦ by
    have := hmin3_1 q1 hq1 h1
    by_contra hlt; push Not at hlt; have : q2 = 6 := by omega
    subst this; exact absurd hq2 (by decide)
  have hmin5_1 : ∀ q : ℕ, q.Prime → 5 < q → 7 ≤ q := fun q hq h ↦ by
    by_contra hlt; push Not at hlt; interval_cases q; exact absurd hq (by decide)
  have hmin5_2 : ∀ q1 q2 : ℕ, q1.Prime → q2.Prime → 5 < q1 → q1 < q2 → 11 ≤ q2 := fun q1 q2 hq1 hq2 h1 h12 ↦ by
    have := hmin5_1 q1 hq1 h1
    have hq2_gt : 7 < q2 := by omega
    by_contra hlt; push Not at hlt; interval_cases q2 <;> exact absurd hq2 (by decide)
  have hmin7_1 : ∀ q : ℕ, q.Prime → 7 < q → 11 ≤ q := fun q hq h ↦ by
    by_contra hlt; push Not at hlt; interval_cases q <;> exact absurd hq (by decide)
  rcases hps_cases with rfl | rfl | rfl
  · -- `ps = 3`, `T1 ⊆ {2}`
    have hT1_sub : T1 ⊆ ({2} : Finset ℕ) := by
      intro p hp; have h1 := hT1 p hp; have := h1.1.two_le; simp; omega
    have hT1_cases : T1 = ([] : List ℕ).toFinset ∨ T1 = ([2] : List ℕ).toFinset := by
      by_cases h2 : 2 ∈ T1
      · right; ext p
        simp only [List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
        exact ⟨fun hp ↦ Finset.mem_singleton.mp (hT1_sub hp), fun hp ↦ hp ▸ h2⟩
      · left; ext p; simp only [List.toFinset_nil, Finset.notMem_empty, iff_false]
        intro hp; exact h2 (Finset.mem_singleton.mp (hT1_sub hp) ▸ hp)
    rcases hT1_cases with rfl | rfl
    · exact small_ps_case hps (by omega) [] (by decide) (by decide) 5 18 (by omega) hmin3_1 (by decide) (by decide) (by decide) 0 4
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_from_margin (by omega) [] (by decide) (by decide) 5 7 (by omega) (by omega) hmin3_1 hmin3_2 0 4 6 (by decide)
          (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [2] (by decide) (by decide) 5 18 (by omega) hmin3_1 (by decide) (by decide) (by decide) (-4) 5
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_from_margin (by omega) [2] (by decide) (by decide) 5 7 (by omega) (by omega) hmin3_1 hmin3_2 (-4) 5 3 (by decide)
          (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
  · -- `ps = 5`, `T1 ⊆ {2, 3}`
    have hT1_sub : T1 ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp; have h1 := hT1 p hp; have := h1.1.two_le; have hplt := h1.2
      have : p = 2 ∨ p = 3 := by interval_cases p <;> first | exact Or.inl rfl | exact Or.inr rfl | (exfalso; exact absurd h1.1 (by decide))
      simp [this]
    have hT1_cases : T1 = ([] : List ℕ).toFinset ∨ T1 = ([2] : List ℕ).toFinset ∨
        T1 = ([3] : List ℕ).toFinset ∨ T1 = ([2, 3] : List ℕ).toFinset := by
      have hmem : ∀ p ∈ T1, p = 2 ∨ p = 3 := fun p hp ↦ by simpa using hT1_sub hp
      by_cases h2 : 2 ∈ T1 <;> by_cases h3 : 3 ∈ T1
      · right; right; right; ext p; simp; exact ⟨hmem p, fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
      · right; left; ext p; simp; exact ⟨fun hp ↦ by rcases hmem p hp with rfl | rfl; rfl; exact absurd hp h3, fun h ↦ h ▸ h2⟩
      · right; right; left; ext p; simp; exact ⟨fun hp ↦ by rcases hmem p hp with rfl | rfl; exact absurd hp h2; rfl, fun h ↦ h ▸ h3⟩
      · left; ext p; simp; intro hp; rcases hmem p hp with rfl | rfl <;> contradiction
    rcases hT1_cases with rfl | rfl | rfl | rfl
    · exact small_ps_case hps (by omega) [] (by decide) (by decide) 7 35 (by omega) hmin5_1 (by decide) (by decide) (by decide) 0 8
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_from_margin (by omega) [] (by decide) (by decide) 7 11 (by omega) (by omega) hmin5_1 hmin5_2 0 8 30 (by decide)
          (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [2] (by decide) (by decide) 7 35 (by omega) hmin5_1 (by decide) (by decide) (by decide) (-8) 11
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_from_margin (by omega) [2] (by decide) (by decide) 7 11 (by omega) (by omega) hmin5_1 hmin5_2 (-8) 11 15 (by decide)
          (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [3] (by decide) (by decide) 7 35 (by omega) hmin5_1 (by decide) (by decide) (by decide) (-15) 21
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_from_margin (by omega) [3] (by decide) (by decide) 7 11 (by omega) (by omega) hmin5_1 hmin5_2 (-15) 21 10 (by decide)
          (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [2, 3] (by decide) (by decide) 7 35 (by omega) hmin5_1 (by decide) (by decide) (by decide) (-36) 42
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_from_margin (by omega) [2, 3] (by decide) (by decide) 7 11 (by omega) (by omega) hmin5_1 hmin5_2 (-36) 42 5 (by decide)
          (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
  · -- `ps = 7`, `T1 ⊆ {2, 3, 5}`
    have hT1_sub : T1 ⊆ ({2, 3, 5} : Finset ℕ) := by
      intro p hp; have h1 := hT1 p hp; have := h1.1.two_le; have hplt := h1.2
      have : p = 2 ∨ p = 3 ∨ p = 5 := by
        interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | (exfalso; exact absurd h1.1 (by decide))
      simp [this]
    have hT1_cases : T1 = ([] : List ℕ).toFinset ∨ T1 = ([2] : List ℕ).toFinset ∨
        T1 = ([3] : List ℕ).toFinset ∨ T1 = ([5] : List ℕ).toFinset ∨
        T1 = ([2, 3] : List ℕ).toFinset ∨ T1 = ([2, 5] : List ℕ).toFinset ∨
        T1 = ([3, 5] : List ℕ).toFinset ∨ T1 = ([2, 3, 5] : List ℕ).toFinset := by
      have hmem : ∀ p ∈ T1, p = 2 ∨ p = 3 ∨ p = 5 := fun p hp ↦ by simpa using hT1_sub hp
      by_cases h2 : 2 ∈ T1 <;> by_cases h3 : 3 ∈ T1 <;> by_cases h5 : 5 ∈ T1
      · right; right; right; right; right; right; right
        ext p; simp; exact ⟨hmem p, fun h ↦ by rcases h with rfl | rfl | rfl <;> assumption⟩
      · right; right; right; right; left
        ext p; simp; exact ⟨fun hp ↦ by rcases hmem p hp with rfl | rfl | rfl; exact Or.inl rfl; exact Or.inr rfl; exact absurd hp h5,
          fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
      · right; right; right; right; right; left
        ext p; simp; exact ⟨fun hp ↦ by rcases hmem p hp with rfl | rfl | rfl; exact Or.inl rfl; exact absurd hp h3; exact Or.inr rfl,
          fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
      · right; left
        ext p; simp; exact ⟨fun hp ↦ by rcases hmem p hp with rfl | rfl | rfl; rfl; exact absurd hp h3; exact absurd hp h5,
          fun h ↦ h ▸ h2⟩
      · right; right; right; right; right; right; left
        ext p; simp; exact ⟨fun hp ↦ by rcases hmem p hp with rfl | rfl | rfl; exact absurd hp h2; exact Or.inl rfl; exact Or.inr rfl,
          fun h ↦ by rcases h with rfl | rfl <;> assumption⟩
      · right; right; left
        ext p; simp; exact ⟨fun hp ↦ by rcases hmem p hp with rfl | rfl | rfl; exact absurd hp h2; rfl; exact absurd hp h5,
          fun h ↦ h ▸ h3⟩
      · right; right; right; left
        ext p; simp; exact ⟨fun hp ↦ by rcases hmem p hp with rfl | rfl | rfl; exact absurd hp h2; exact absurd hp h3; rfl,
          fun h ↦ h ▸ h5⟩
      · left
        ext p; simp; intro hp; rcases hmem p hp with rfl | rfl | rfl <;> contradiction
    rcases hT1_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_ps_case hps (by omega) [] (by decide) (by decide) 11 77 (by omega) hmin7_1 (by decide) (by decide) (by decide) 0 12
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_ps7 [] (by decide) (by decide) (by decide) 0 12 (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [2] (by decide) (by decide) 11 77 (by omega) hmin7_1 (by decide) (by decide) (by decide) (-12) 17
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_ps7 [2] (by decide) (by decide) (by decide) (-12) 17 (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [3] (by decide) (by decide) 11 77 (by omega) hmin7_1 (by decide) (by decide) (by decide) (-24) 34
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_ps7 [3] (by decide) (by decide) (by decide) (-24) 34 (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [5] (by decide) (by decide) 11 77 (by omega) hmin7_1 (by decide) (by decide) (by decide) (-40) 60
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_ps7 [5] (by decide) (by decide) (by decide) (-40) 60 (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [2, 3] (by decide) (by decide) 11 77 (by omega) hmin7_1 (by decide) (by decide) (by decide) (-58) 68
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_ps7 [2, 3] (by decide) (by decide) (by decide) (-58) 68 (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [2, 5] (by decide) (by decide) 11 77 (by omega) hmin7_1 (by decide) (by decide) (by decide) (-100) 120
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_ps7 [2, 5] (by decide) (by decide) (by decide) (-100) 120 (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [3, 5] (by decide) (by decide) 11 77 (by omega) hmin7_1 (by decide) (by decide) (by decide) (-180) 220
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_ps7 [3, 5] (by decide) (by decide) (by decide) (-180) 220 (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb
    · exact small_ps_case hps (by omega) [2, 3, 5] (by decide) (by decide) 11 77 (by omega) hmin7_1 (by decide) (by decide) (by decide) (-400) 440
        (by decide) (by decide) (by decide) (by norm_num [phiList])
        (hr2_ps7 [2, 3, 5] (by decide) (by decide) (by decide) (-400) 440 (by decide) (by decide) (by norm_num [phiList])) hT2 hcard hu hu_lb

/-! ### Complete Theorem 3 (Ahlswede-Khachatrian 1996) & empty-`T2` corollary -/

theorem theorem3_phiSet {ps : ℕ} (hps : ps.Prime) (hps3 : 3 ≤ ps)
    {T1 T2 : Finset ℕ}
    (hT1 : ∀ p ∈ T1, p.Prime ∧ p < ps)
    (hT2 : ∀ p ∈ T2, p.Prime ∧ ps < p)
    {u : ℚ} (hu : 0 ≤ u)
    (hu_lb : (∏ p ∈ T2, (p : ℚ)) / (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1), (p : ℚ)) ≤ u) :
    2 * (phiSet u (T1 ∪ T2)).card ≤ (phiSet (u * ps) (T1 ∪ T2)).card := by
  by_cases h11 : 11 ≤ ps
  · exact theorem3_ge_eleven hps h11 hT1 hT2 hu hu_lb
  · push Not at h11
    have h7 : ps ≤ 7 := by
      have : ps ≠ 8 ∧ ps ≠ 9 ∧ ps ≠ 10 := ⟨by rintro rfl; exact absurd hps (by decide),
        by rintro rfl; exact absurd hps (by decide), by rintro rfl; exact absurd hps (by decide)⟩
      omega
    by_cases hcard : T2.card ≤ 2
    · exact theorem3_small_ps hps hps3 h7 hT1 hT2 hcard hu hu_lb
    · push Not at hcard
      have hT2_ne : T2.Nonempty := Finset.card_pos.mp (by omega)
      have hpi7 : Nat.primeCounting ps - 1 ≤ 3 := by
        have hle := Nat.monotone_primeCounting h7
        have h4 : Nat.primeCounting 7 = 4 := by decide
        omega
      exact theorem3_of_318 hps hps3 hT1 hT2 hT2_ne hu hu_lb
        (cond318_small_primes hps hps3 (by omega) hT2 (by omega))

/-- Special `T2 = ∅` case valid for ALL `u ≥ 0` (used in Section 5 Part 2 for (5.14)). -/
theorem two_mul_phiSet_le_empty {ps : ℕ} (hps : ps.Prime) (hps3 : 3 ≤ ps)
    {T1 : Finset ℕ} (hT1 : ∀ p ∈ T1, p.Prime ∧ p < ps)
    {u : ℚ} (hu : 0 ≤ u) :
    2 * (phiSet u T1).card ≤ (phiSet (u * ps) T1).card := by
  by_cases hu1 : u < 1
  · have hfl : ⌊u⌋₊ = 0 := Nat.floor_eq_zero.mpr hu1
    have hempty : phiSet u T1 = ∅ := by ext x; simp [phiSet, hfl]
    simp [hempty]
  · push Not at hu1
    have h1 := theorem3_phiSet hps hps3 hT1 (T2 := ∅) (by simp) hu (by
      simp only [Finset.prod_empty]
      have hpos : 0 < ∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1), p :=
        Finset.prod_pos fun p hp ↦ (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2.pos
      have hge1 : (1 : ℚ) ≤ ∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1), (p : ℚ) := by
        rw [← Nat.cast_prod]; exact_mod_cast (by omega : 1 ≤ ∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1), p)
      have hdiv : (1 : ℚ) / (∏ p ∈ ((Finset.Icc 1 ps).filter Nat.Prime \ T1), (p : ℚ)) ≤ 1 :=
        (div_le_one (by linarith)).mpr hge1
      linarith)
    simpa using h1

end JSP000428
