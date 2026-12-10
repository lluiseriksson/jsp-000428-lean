import JSP000428.Defs

open Finset

namespace JSP000428

/-! ### Upset, radical closure (downset), and primitive generating sets -/

lemma isUpset_of_optimal {n : ℕ} {Q A : Finset ℕ} (hopt : IsQOptimal n Q A)
    {a m : ℕ} (ha : a ∈ A) (hm : m ∈ Finset.Icc 1 n) (hdvd : a ∣ m) : m ∈ A := by
  by_contra hm_not
  have hadm : IsQAdmissible n Q (insert m A) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact hm
      · exact hopt.1.1 hxA
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hxA <;>
        rcases Finset.mem_insert.mp hy with rfl | hyA
      · have h1 : 1 < Nat.gcd a a := hopt.1.2.1 a ha a ha
        rw [Nat.gcd_self] at h1 ⊢
        exact lt_of_lt_of_le h1 (Nat.le_of_dvd (Finset.mem_Icc.mp hm).1 hdvd)
      · have h1 : 1 < Nat.gcd a y := hopt.1.2.1 a ha y hyA
        exact lt_of_lt_of_le h1 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y (Finset.mem_Icc.mp hm).1)
          (Nat.gcd_dvd_gcd_of_dvd_left y hdvd))
      · have h1 : 1 < Nat.gcd x a := hopt.1.2.1 x hxA a ha
        exact lt_of_lt_of_le h1 (Nat.le_of_dvd (Nat.gcd_pos_of_pos_right x (Finset.mem_Icc.mp hm).1)
          (Nat.gcd_dvd_gcd_of_dvd_right x hdvd))
      · exact hopt.1.2.1 x hxA y hyA
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · obtain ⟨q, hqQ, hqa⟩ := hopt.1.2.2 a ha
        exact ⟨q, hqQ, dvd_trans hqa hdvd⟩
      · exact hopt.1.2.2 x hxA
  have hle := card_le_maxQCard hadm
  rw [Finset.card_insert_of_notMem hm_not, hopt.2] at hle
  omega

lemma rad_mem_of_optimal {n : ℕ} {Q A : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hopt : IsQOptimal n Q A) {a : ℕ} (ha : a ∈ A) : rad a ∈ A := by
  by_contra hrad_not
  have ha_icc := Finset.mem_Icc.mp (hopt.1.1 ha)
  have ha0 : a ≠ 0 := by omega
  have hrad_icc : rad a ∈ Finset.Icc 1 n :=
    Finset.mem_Icc.mpr ⟨rad_pos a, le_trans (rad_le ha0) ha_icc.2⟩
  have hadm : IsQAdmissible n Q (insert (rad a) A) := by
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · exact hrad_icc
      · exact hopt.1.1 hxA
    · intro x hx y hy
      rcases Finset.mem_insert.mp hx with rfl | hxA <;>
        rcases Finset.mem_insert.mp hy with rfl | hyA
      · have h1 : 1 < Nat.gcd a a := hopt.1.2.1 a ha a ha
        have hpos : 0 < Nat.gcd (rad a) (rad a) := by rw [Nat.gcd_self]; exact rad_pos a
        by_contra hle
        have heq1 : Nat.gcd (rad a) (rad a) = 1 := by omega
        have heq2 : Nat.gcd a (rad a) = 1 := (gcd_rad_eq_one_iff ha0).mp heq1
        rw [Nat.gcd_comm] at heq2
        have heq3 : Nat.gcd a a = 1 := by
          rw [Nat.gcd_comm]; exact (gcd_rad_eq_one_iff ha0).mp heq2
        omega
      · have h1 : 1 < Nat.gcd a y := hopt.1.2.1 a ha y hyA
        have hpos : 0 < Nat.gcd (rad a) y := Nat.gcd_pos_of_pos_left y (rad_pos a)
        by_contra hle
        have heq1 : Nat.gcd (rad a) y = 1 := by omega
        have heq2 : Nat.gcd a y = 1 := (gcd_rad_eq_one_iff ha0).mp heq1
        omega
      · have h1 : 1 < Nat.gcd x a := hopt.1.2.1 x hxA a ha
        have hpos : 0 < Nat.gcd x (rad a) := Nat.gcd_pos_of_pos_right x (rad_pos a)
        by_contra hle
        have heq1 : Nat.gcd x (rad a) = 1 := by omega
        rw [Nat.gcd_comm] at heq1
        have heq2 : Nat.gcd a x = 1 := (gcd_rad_eq_one_iff ha0).mp heq1
        rw [Nat.gcd_comm] at heq2
        omega
      · exact hopt.1.2.1 x hxA y hyA
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxA
      · obtain ⟨q, hqQ, hqa⟩ := hopt.1.2.2 a ha
        exact ⟨q, hqQ, Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hQ q hqQ, hqa, ha0⟩)⟩
      · exact hopt.1.2.2 x hxA
  have hle := card_le_maxQCard hadm
  rw [Finset.card_insert_of_notMem hrad_not, hopt.2] at hle
  omega

lemma primitive_subset (A : Finset ℕ) : primitive A ⊆ A :=
  Finset.filter_subset _ _

lemma primitive_dvd_of_mem {A : Finset ℕ} (hpos : ∀ a ∈ A, 0 < a) {a : ℕ} (ha : a ∈ A) :
    ∃ b ∈ primitive A, b ∣ a := by
  induction a using Nat.strong_induction_on with
  | _ a ih =>
    by_cases hprim : ∀ b ∈ A, b ∣ a → b = a
    · exact ⟨a, Finset.mem_filter.mpr ⟨ha, hprim⟩, dvd_rfl⟩
    · push Not at hprim
      obtain ⟨b, hbA, hba, hbne⟩ := hprim
      have hblt : b < a := lt_of_le_of_ne (Nat.le_of_dvd (hpos a ha) hba) hbne
      obtain ⟨c, hcP, hcb⟩ := ih b hblt hbA
      exact ⟨c, hcP, dvd_trans hcb hba⟩

lemma multiples_primitive_eq {n : ℕ} {Q A : Finset ℕ} (hopt : IsQOptimal n Q A) :
    multiples n (primitive A) = A := by
  ext m
  simp only [multiples, Finset.mem_filter]
  constructor
  · rintro ⟨hm, g, hgP, hgm⟩
    exact isUpset_of_optimal hopt (primitive_subset A hgP) hm hgm
  · intro hmA
    refine ⟨hopt.1.1 hmA, primitive_dvd_of_mem (fun a ha ↦ (Finset.mem_Icc.mp (hopt.1.1 ha)).1) hmA⟩

lemma primitive_squarefree {n : ℕ} {Q A : Finset ℕ} (hQ : ∀ q ∈ Q, q.Prime)
    (hopt : IsQOptimal n Q A) {a : ℕ} (ha : a ∈ primitive A) : Squarefree a := by
  have haA : a ∈ A := primitive_subset A ha
  have hradA : rad a ∈ A := rad_mem_of_optimal hQ hopt haA
  have hprim := (Finset.mem_filter.mp ha).2
  have heq : rad a = a := hprim (rad a) hradA (rad_dvd a)
  rw [← heq]
  exact rad_squarefree a

lemma primitive_of_multiples_subset {n : ℕ} {G : Finset ℕ} (hG : ∀ g ∈ G, 1 ≤ g) :
    primitive (multiples n G) ⊆ G := by
  intro a ha
  have haM : a ∈ multiples n G := primitive_subset _ ha
  have ha_icc : a ∈ Finset.Icc 1 n := (Finset.mem_filter.mp haM).1
  obtain ⟨g, hgG, hga⟩ := (Finset.mem_filter.mp haM).2
  have hg_le : g ≤ a := Nat.le_of_dvd (Finset.mem_Icc.mp ha_icc).1 hga
  have hgM : g ∈ multiples n G :=
    Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hG g hgG, le_trans hg_le (Finset.mem_Icc.mp ha_icc).2⟩,
      g, hgG, dvd_rfl⟩
  have heq : g = a := (Finset.mem_filter.mp ha).2 g hgM hga
  rwa [← heq]

/-! ### Left-pushing operator `L_{p, q}` -/

/-- Replace the `q`-power factor of `a` by the same power of `p`. -/
def swapPQ (p q a : ℕ) : ℕ :=
  (a / q ^ a.factorization q) * p ^ a.factorization q

/-- `B_1`: elements of `B` divisible by `q`, not by `p`, whose `swapPQ p q` image is not in `B`. -/
def pushDomain (p q : ℕ) (B : Finset ℕ) : Finset ℕ :=
  B.filter fun b ↦ q ∣ b ∧ ¬ p ∣ b ∧ swapPQ p q b ∉ B

/-- `L_{p, q}(B)`: left pushing from prime `q` to smaller prime `p`. -/
def leftPush (p q : ℕ) (B : Finset ℕ) : Finset ℕ :=
  (B \ pushDomain p q B) ∪ (pushDomain p q B).image (swapPQ p q)

/-- `B ∈ C(Q)`: left-compressed with respect to `Q`. -/
def IsLeftCompressed (Q B : Finset ℕ) : Prop :=
  ∀ p q, p.Prime → q.Prime → p < q → (q ∉ Q ∨ (p ∈ Q ∧ q ∈ Q)) →
    ∀ b ∈ B, q ∣ b → ¬ p ∣ b → swapPQ p q b ∈ B

lemma swapPQ_parts {p q a : ℕ} (_hp : p.Prime) (hq : q.Prime) (_hpq : p ≠ q)
    (ha0 : a ≠ 0) (hqa : q ∣ a) (hpa : ¬ p ∣ a) :
    let k := a.factorization q
    let a1 := a / q ^ k
    1 ≤ k ∧ a = a1 * q ^ k ∧ ¬ q ∣ a1 ∧ ¬ p ∣ a1 ∧ swapPQ p q a = a1 * p ^ k := by
  intro k a1
  have hk_pos : 0 < k := hq.factorization_pos_of_dvd ha0 hqa
  have hqk_dvd : q ^ k ∣ a := Nat.ordProj_dvd a q
  have ha_eq : a = a1 * q ^ k := (Nat.div_mul_cancel hqk_dvd).symm
  have hq_not_a1 : ¬ q ∣ a1 := by
    intro hqa1
    have hqk1 : q ^ (k + 1) ∣ a := by
      rw [ha_eq, pow_succ']
      exact mul_dvd_mul_right hqa1 (q ^ k)
    have hle : k + 1 ≤ k := (hq.pow_dvd_iff_le_factorization ha0).mp hqk1
    omega
  have hp_not_a1 : ¬ p ∣ a1 := by
    intro hpa1
    exact hpa (ha_eq ▸ dvd_mul_of_dvd_left hpa1 _)
  exact ⟨hk_pos, ha_eq, hq_not_a1, hp_not_a1, rfl⟩

lemma swapPQ_pos {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha0 : a ≠ 0) (hqa : q ∣ a) (hpa : ¬ p ∣ a) : 0 < swapPQ p q a := by
  obtain ⟨_, ha_eq, _, _, hswap⟩ := swapPQ_parts hp hq hpq ha0 hqa hpa
  have ha1_pos : 0 < a / q ^ a.factorization q :=
    Nat.pos_of_ne_zero fun h0 ↦ ha0 (by rw [ha_eq, h0, zero_mul])
  rw [hswap]
  exact Nat.mul_pos ha1_pos (pow_pos hp.pos _)

lemma swapPQ_lt {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (ha0 : a ≠ 0) (hqa : q ∣ a) (hpa : ¬ p ∣ a) : swapPQ p q a < a := by
  obtain ⟨hk, ha_eq, _, _, hswap⟩ := swapPQ_parts hp hq (ne_of_lt hpq) ha0 hqa hpa
  have ha1_pos : 0 < a / q ^ a.factorization q :=
    Nat.pos_of_ne_zero fun h0 ↦ ha0 (by rw [ha_eq, h0, zero_mul])
  rw [hswap]
  conv_rhs => rw [ha_eq]
  exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left hpq (by omega)) ha1_pos

lemma swapPQ_dvd_p {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha0 : a ≠ 0) (hqa : q ∣ a) (hpa : ¬ p ∣ a) : p ∣ swapPQ p q a := by
  obtain ⟨hk, _, _, _, hswap⟩ := swapPQ_parts hp hq hpq ha0 hqa hpa
  rw [hswap]
  exact dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) _

lemma swapPQ_not_dvd_q {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha0 : a ≠ 0) (hqa : q ∣ a) (hpa : ¬ p ∣ a) : ¬ q ∣ swapPQ p q a := by
  obtain ⟨_, _, hq_not_a1, _, hswap⟩ := swapPQ_parts hp hq hpq ha0 hqa hpa
  rw [hswap]
  intro hqd
  rcases hq.dvd_mul.mp hqd with h1 | h2
  · exact hq_not_a1 h1
  · have hqp : q ∣ p := hq.dvd_of_dvd_pow h2
    exact hpq ((Nat.prime_dvd_prime_iff_eq hq hp).mp hqp).symm

lemma swapPQ_factorization_p {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha0 : a ≠ 0) (hqa : q ∣ a) (hpa : ¬ p ∣ a) :
    (swapPQ p q a).factorization p = a.factorization q := by
  obtain ⟨_, ha_eq, _, hp_not_a1, hswap⟩ := swapPQ_parts hp hq hpq ha0 hqa hpa
  have ha1_ne : a / q ^ a.factorization q ≠ 0 := by
    intro h0; rw [h0, zero_mul] at ha_eq; exact ha0 ha_eq
  rw [hswap, Nat.factorization_mul ha1_ne (pow_ne_zero _ hp.ne_zero), Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hp_not_a1, zero_add, hp.factorization_pow,
    Finsupp.single_eq_same]

lemma swapPQ_inv {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (ha0 : a ≠ 0) (hqa : q ∣ a) (hpa : ¬ p ∣ a) :
    swapPQ q p (swapPQ p q a) = a := by
  obtain ⟨_, ha_eq, _, _, hswap⟩ := swapPQ_parts hp hq hpq ha0 hqa hpa
  have hfac := swapPQ_factorization_p hp hq hpq ha0 hqa hpa
  change (swapPQ p q a / p ^ (swapPQ p q a).factorization p) *
    q ^ (swapPQ p q a).factorization p = a
  rw [hfac, hswap, Nat.mul_div_cancel _ (pow_pos hp.pos _)]
  exact ha_eq.symm

lemma swapPQ_injOn {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) {S : Finset ℕ}
    (hS : ∀ a ∈ S, a ≠ 0 ∧ q ∣ a ∧ ¬ p ∣ a) :
    Set.InjOn (swapPQ p q) (S : Set ℕ) := by
  intro a ha b hb hab
  obtain ⟨ha0, hqa, hpa⟩ := hS a ha
  obtain ⟨hb0, hqb, hpb⟩ := hS b hb
  have h1 := congrArg (swapPQ q p) hab
  rw [swapPQ_inv hp hq hpq ha0 hqa hpa, swapPQ_inv hp hq hpq hb0 hqb hpb] at h1
  exact h1

lemma swapPQ_squarefree_eq {p q a : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hsq : Squarefree a) (hqa : q ∣ a) (hpa : ¬ p ∣ a) :
    swapPQ p q a = (a / q) * p ∧ a = (a / q) * q := by
  have ha0 : a ≠ 0 := hsq.ne_zero
  obtain ⟨hk, ha_eq, _, _, hswap⟩ := swapPQ_parts hp hq hpq ha0 hqa hpa
  have hk1 : a.factorization q = 1 := by
    by_contra hne
    have h2 : 2 ≤ a.factorization q := by omega
    have hq2 : q * q ∣ a := by
      rw [← sq]
      exact dvd_trans (pow_dvd_pow q h2) (Nat.ordProj_dvd a q)
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq) q hq hq2
  simp only [hk1, pow_one] at ha_eq hswap
  exact ⟨hswap, ha_eq⟩

lemma squarefree_of_swapPQ_squarefree {p q b : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hb0 : b ≠ 0) (hqb : q ∣ b) (hpb : ¬ p ∣ b) (hsq : Squarefree (swapPQ p q b)) :
    Squarefree b := by
  obtain ⟨hk, hb_eq, hq_not_b1, _, hswap⟩ := swapPQ_parts hp hq hpq hb0 hqb hpb
  have hk1 : b.factorization q = 1 := by
    by_contra hne
    have h2 : 2 ≤ b.factorization q := by omega
    have hp2 : p * p ∣ swapPQ p q b := by
      rw [hswap, ← sq]
      exact dvd_mul_of_dvd_right (pow_dvd_pow p h2) _
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq) p hp hp2
  simp only [hk1, pow_one] at hb_eq hswap hq_not_b1
  rw [Nat.squarefree_iff_prime_squarefree]
  intro r hr hr2
  rw [hb_eq] at hr2
  by_cases hrq : r = q
  · subst hrq
    have hq_dvd_b1 : r ∣ b / r := (mul_dvd_mul_iff_right hr.ne_zero).mp hr2
    exact hq_not_b1 hq_dvd_b1
  · have hcop : Nat.Coprime (r * r) q := by
      have h1 : Nat.Coprime r q := (hr.coprime_iff_not_dvd).mpr (fun h ↦
        hrq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h))
      exact h1.mul_left h1
    have hr2_b1 : r * r ∣ b / q := hcop.dvd_of_dvd_mul_right hr2
    exact (Nat.squarefree_iff_prime_squarefree.mp hsq) r hr
      (hswap ▸ dvd_mul_of_dvd_left hr2_b1 _)

/-! ### Cardinality, sum, admissibility, and Lemma 4 for `leftPush` -/

lemma leftPush_disjoint (p q : ℕ) (B : Finset ℕ) :
    Disjoint (B \ pushDomain p q B) ((pushDomain p q B).image (swapPQ p q)) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp hx2
  have hb_not : swapPQ p q b ∉ B := (Finset.mem_filter.mp hbD).2.2.2
  exact hb_not (Finset.mem_sdiff.mp hx1).1

lemma leftPush_card {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {B : Finset ℕ} (hB0 : ∀ b ∈ B, b ≠ 0) :
    (leftPush p q B).card = B.card := by
  unfold leftPush
  rw [Finset.card_union_of_disjoint (leftPush_disjoint p q B)]
  have hinj : Set.InjOn (swapPQ p q) (pushDomain p q B : Set ℕ) :=
    swapPQ_injOn hp hq hpq (fun b hb ↦ by
      have hf := Finset.mem_filter.mp hb
      exact ⟨hB0 b hf.1, hf.2.1, hf.2.2.1⟩)
  rw [Finset.card_image_of_injOn hinj]
  exact Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ _)

lemma leftPush_sum_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    {B : Finset ℕ} (hB0 : ∀ b ∈ B, b ≠ 0) (hne : (pushDomain p q B).Nonempty) :
    ∑ x ∈ leftPush p q B, x < ∑ x ∈ B, x := by
  unfold leftPush
  rw [Finset.sum_union (leftPush_disjoint p q B)]
  have hinj : Set.InjOn (swapPQ p q) (pushDomain p q B : Set ℕ) :=
    swapPQ_injOn hp hq (ne_of_lt hpq) (fun b hb ↦ by
      have hf := Finset.mem_filter.mp hb
      exact ⟨hB0 b hf.1, hf.2.1, hf.2.2.1⟩)
  rw [Finset.sum_image hinj]
  have hsub : pushDomain p q B ⊆ B := Finset.filter_subset _ _
  have hdecomp : ∑ x ∈ B, x = ∑ x ∈ B \ pushDomain p q B, x + ∑ x ∈ pushDomain p q B, x :=
    (Finset.sum_sdiff hsub).symm
  rw [hdecomp]
  have hlt : ∑ b ∈ pushDomain p q B, swapPQ p q b < ∑ b ∈ pushDomain p q B, b := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro b hb
    have hf := Finset.mem_filter.mp hb
    exact swapPQ_lt hp hq hpq (hB0 b hf.1) hf.2.1 hf.2.2.1
  omega

lemma leftPush_isQAdmissible {n p q : ℕ} {Q B : Finset ℕ}
    (hQ : ∀ r ∈ Q, r.Prime)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hallow : q ∉ Q ∨ (p ∈ Q ∧ q ∈ Q))
    (hB : IsQAdmissible n Q B) :
    IsQAdmissible n Q (leftPush p q B) := by
  have hB0 : ∀ b ∈ B, b ≠ 0 := fun b hb ↦ by
    have := (Finset.mem_Icc.mp (hB.1 hb)).1; omega
  have hpne : p ≠ q := ne_of_lt hpq
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hB.1 (Finset.mem_sdiff.mp hx1).1
    · obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp hx2
      have hf := Finset.mem_filter.mp hbD
      have hb_icc := Finset.mem_Icc.mp (hB.1 hf.1)
      exact Finset.mem_Icc.mpr ⟨swapPQ_pos hp hq hpne (hB0 b hf.1) hf.2.1 hf.2.2.1,
        le_trans (le_of_lt (swapPQ_lt hp hq hpq (hB0 b hf.1) hf.2.1 hf.2.2.1)) hb_icc.2⟩
  · intro x hx y hy
    have cross : ∀ a ∈ B \ pushDomain p q B, ∀ c ∈ (pushDomain p q B).image (swapPQ p q),
        1 < Nat.gcd a c := by
      intro a ha c hc
      have haB : a ∈ B := (Finset.mem_sdiff.mp ha).1
      have ha_notD : a ∉ pushDomain p q B := (Finset.mem_sdiff.mp ha).2
      obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp hc
      have hbf := Finset.mem_filter.mp hbD
      obtain ⟨hk, hb_eq, hq_not_b1, hp_not_b1, hswap_b⟩ :=
        swapPQ_parts hp hq hpne (hB0 b hbf.1) hbf.2.1 hbf.2.2.1
      set b1 := b / q ^ b.factorization q
      have hpos : 0 < Nat.gcd a (swapPQ p q b) :=
        Nat.gcd_pos_of_pos_left _ (Finset.mem_Icc.mp (hB.1 haB)).1
      by_contra hle
      have hcop : Nat.gcd a (swapPQ p q b) = 1 := by omega
      have hpa : ¬ p ∣ a := by
        intro hpa'
        have hp1 : p ∣ 1 := hcop ▸ Nat.dvd_gcd hpa' (swapPQ_dvd_p hp hq hpne (hB0 b hbf.1) hbf.2.1 hbf.2.2.1)
        exact hp.not_dvd_one hp1
      have hcop_ab1 : Nat.gcd a b1 = 1 := by
        have hd : Nat.gcd a b1 ∣ Nat.gcd a (swapPQ p q b) :=
          Nat.gcd_dvd_gcd_of_dvd_right a (hswap_b ▸ dvd_mul_right b1 _)
        exact Nat.eq_one_of_dvd_one (hcop ▸ hd)
      have hqa : q ∣ a := by
        have hgt : 1 < Nat.gcd a b := hB.2.1 a haB b hbf.1
        obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd a b ≠ 1)
        have hra : r ∣ a := dvd_trans hrd (Nat.gcd_dvd_left a b)
        have hrb : r ∣ b := dvd_trans hrd (Nat.gcd_dvd_right a b)
        rw [hb_eq] at hrb
        rcases hr.dvd_mul.mp hrb with hrb1 | hrqk
        · exact absurd (hcop_ab1 ▸ Nat.dvd_gcd hra hrb1) hr.not_dvd_one
        · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrqk)
          rwa [← hrq]
      have ha'_in : swapPQ p q a ∈ B := by
        by_contra hnot
        exact ha_notD (Finset.mem_filter.mpr ⟨haB, hqa, hpa, hnot⟩)
      have hgt' : 1 < Nat.gcd (swapPQ p q a) b := hB.2.1 (swapPQ p q a) ha'_in b hbf.1
      obtain ⟨r, hr, hrd⟩ := Nat.exists_prime_and_dvd (by omega : Nat.gcd (swapPQ p q a) b ≠ 1)
      have hra' : r ∣ swapPQ p q a := dvd_trans hrd (Nat.gcd_dvd_left _ _)
      have hrb : r ∣ b := dvd_trans hrd (Nat.gcd_dvd_right _ _)
      obtain ⟨_, ha_eq, hq_not_a1, _, hswap_a⟩ :=
        swapPQ_parts hp hq hpne (hB0 a haB) hqa hpa
      rw [hswap_a] at hra'
      rcases hr.dvd_mul.mp hra' with hra1 | hrpk
      · have hra : r ∣ a := ha_eq ▸ dvd_mul_of_dvd_left hra1 _
        rw [hb_eq] at hrb
        rcases hr.dvd_mul.mp hrb with hrb1 | hrqk
        · exact hr.not_dvd_one (hcop_ab1 ▸ Nat.dvd_gcd hra hrb1)
        · have hrq : r = q := (Nat.prime_dvd_prime_iff_eq hr hq).mp (hr.dvd_of_dvd_pow hrqk)
          exact hq_not_a1 (hrq ▸ hra1)
      · have hrp : r = p := (Nat.prime_dvd_prime_iff_eq hr hp).mp (hr.dvd_of_dvd_pow hrpk)
        exact hbf.2.2.1 (hrp ▸ hrb)
    rcases Finset.mem_union.mp hx with hx1 | hx2 <;>
      rcases Finset.mem_union.mp hy with hy1 | hy2
    · exact hB.2.1 x (Finset.mem_sdiff.mp hx1).1 y (Finset.mem_sdiff.mp hy1).1
    · exact cross x hx1 y hy2
    · rw [Nat.gcd_comm]; exact cross y hy1 x hx2
    · obtain ⟨bx, hbx, rfl⟩ := Finset.mem_image.mp hx2
      obtain ⟨by_, hby, rfl⟩ := Finset.mem_image.mp hy2
      have hxf := Finset.mem_filter.mp hbx
      have hyf := Finset.mem_filter.mp hby
      have hpx := swapPQ_dvd_p hp hq hpne (hB0 bx hxf.1) hxf.2.1 hxf.2.2.1
      have hpy := swapPQ_dvd_p hp hq hpne (hB0 by_ hyf.1) hyf.2.1 hyf.2.2.1
      exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd
        (Nat.gcd_pos_of_pos_left _ (swapPQ_pos hp hq hpne (hB0 bx hxf.1) hxf.2.1 hxf.2.2.1))
        (Nat.dvd_gcd hpx hpy))
  · intro x hx
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · exact hB.2.2 x (Finset.mem_sdiff.mp hx1).1
    · obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp hx2
      have hf := Finset.mem_filter.mp hbD
      obtain ⟨r, hrQ, hrb⟩ := hB.2.2 b hf.1
      have hrp : r.Prime := hQ r hrQ
      obtain ⟨_, hb_eq, _, _, hswap⟩ := swapPQ_parts hp hq hpne (hB0 b hf.1) hf.2.1 hf.2.2.1
      by_cases hrq : r = q
      · subst hrq
        rcases hallow with hnot | ⟨hpQ, -⟩
        · exact absurd hrQ hnot
        · exact ⟨p, hpQ, swapPQ_dvd_p hp hq hpne (hB0 b hf.1) hf.2.1 hf.2.2.1⟩
      · rw [hb_eq] at hrb
        rcases hrp.dvd_mul.mp hrb with hrb1 | hrqk
        · exact ⟨r, hrQ, hswap ▸ dvd_mul_of_dvd_left hrb1 _⟩
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hrp hq).mp (hrp.dvd_of_dvd_pow hrqk)) hrq

lemma leftPush_isQOptimal {n p q : ℕ} {Q A : Finset ℕ}
    (hQ : ∀ r ∈ Q, r.Prime)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hallow : q ∉ Q ∨ (p ∈ Q ∧ q ∈ Q))
    (hopt : IsQOptimal n Q A) :
    IsQOptimal n Q (leftPush p q A) := by
  have hA0 : ∀ a ∈ A, a ≠ 0 := fun a ha ↦ by
    have := (Finset.mem_Icc.mp (hopt.1.1 ha)).1; omega
  refine ⟨leftPush_isQAdmissible hQ hp hq hpq hallow hopt.1, ?_⟩
  rw [leftPush_card hp hq (ne_of_lt hpq) hA0, hopt.2]

/-! ### Lemma 4 (unified for excluded prime set `S`, covering both `S = Q` and `S = ∅`) -/

lemma le_maxPrimeSetOutside_of_dvd {S G : Finset ℕ} {m r : ℕ}
    (hm : m ∈ G) (hr : r.Prime) (hrm : r ∣ m) (hm0 : m ≠ 0) (hrS : r ∉ S) :
    r ≤ maxPrimeSetOutside S G := by
  have hrmem : r ∈ m.primeFactors \ S :=
    Finset.mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hr, hrm, hm0⟩, hrS⟩
  have h1 : r ≤ maxPrimeOutside S m := Finset.le_sup (f := id) hrmem
  exact le_trans h1 (Finset.le_sup (f := maxPrimeOutside S) hm)

lemma leftPush_maxPrimeSetOutside_le {n p q : ℕ} {Q S A : Finset ℕ}
    (hQ : ∀ r ∈ Q, r.Prime)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hallow : q ∉ Q ∨ (p ∈ Q ∧ q ∈ Q))
    (hS : q ∈ S → p ∈ S)
    (hopt : IsQOptimal n Q A) :
    maxPrimeSetOutside S (primitive (leftPush p q A)) ≤ maxPrimeSetOutside S (primitive A) := by
  have hopt' : IsQOptimal n Q (leftPush p q A) :=
    leftPush_isQOptimal hQ hp hq hpq hallow hopt
  have hpne : p ≠ q := ne_of_lt hpq
  have hApos : ∀ a ∈ A, 0 < a := fun a ha ↦ (Finset.mem_Icc.mp (hopt.1.1 ha)).1
  have hA0 : ∀ a ∈ A, a ≠ 0 := fun a ha ↦ (hApos a ha).ne'
  apply Finset.sup_le
  intro c hcP
  apply Finset.sup_le
  intro r hr_mem
  have hr_pf : r ∈ c.primeFactors := (Finset.mem_sdiff.mp hr_mem).1
  have hrS : r ∉ S := (Finset.mem_sdiff.mp hr_mem).2
  have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_pf
  have hrc : r ∣ c := Nat.dvd_of_mem_primeFactors hr_pf
  have hc_sq : Squarefree c := primitive_squarefree hQ hopt' hcP
  have hcA' : c ∈ leftPush p q A := primitive_subset _ hcP
  have hc_icc : c ∈ Finset.Icc 1 n := hopt'.1.1 hcA'
  have hc0 : c ≠ 0 := hc_sq.ne_zero
  rcases Finset.mem_union.mp hcA' with hc1 | hc2
  · -- Case 1: `c ∈ A \ pushDomain p q A`
    have hcA : c ∈ A := (Finset.mem_sdiff.mp hc1).1
    have hc_notD : c ∉ pushDomain p q A := (Finset.mem_sdiff.mp hc1).2
    obtain ⟨m, hmP, hmc⟩ := primitive_dvd_of_mem hApos hcA
    have hm0 : m ≠ 0 := hA0 m (primitive_subset A hmP)
    by_cases hrm : r ∣ m
    · exact le_maxPrimeSetOutside_of_dvd hmP hr hrm hm0 hrS
    · set c0 := c / r
      have hc_eq : c = c0 * r := (Nat.div_mul_cancel hrc).symm
      have hcop_mr : Nat.Coprime m r := (hr.coprime_iff_not_dvd.mpr hrm).symm
      have hmc0 : m ∣ c0 := hcop_mr.dvd_of_dvd_mul_right (hc_eq ▸ hmc)
      have hc0_pos : 0 < c0 := Nat.pos_of_ne_zero fun h0 ↦ hc0 (by rw [hc_eq, h0, zero_mul])
      have hc0_lt : c0 < c := by
        have h1 : 1 < r := hr.one_lt
        nlinarith [hc_eq]
      have hc0_icc : c0 ∈ Finset.Icc 1 n :=
        Finset.mem_Icc.mpr ⟨hc0_pos, le_trans (le_of_lt hc0_lt) (Finset.mem_Icc.mp hc_icc).2⟩
      have hc0A : c0 ∈ A := isUpset_of_optimal hopt (primitive_subset A hmP) hc0_icc hmc0
      by_cases hc0D : c0 ∈ pushDomain p q A
      · have hcf0 := Finset.mem_filter.mp hc0D
        have hc0_sq : Squarefree c0 := hc_sq.squarefree_of_dvd ⟨r, hc_eq⟩
        obtain ⟨hswap_c0, hc0_qeq⟩ := swapPQ_squarefree_eq hp hq hpne hc0_sq hcf0.2.1 hcf0.2.2.1
        set d0 := c0 / q
        have hqc : q ∣ c := hc_eq ▸ dvd_mul_of_dvd_left hcf0.2.1 r
        have hpc : ¬ p ∣ c := by
          intro hpc'
          rw [hc_eq] at hpc'
          rcases hp.dvd_mul.mp hpc' with hpc0 | hpr
          · exact hcf0.2.2.1 hpc0
          · have hrp : p = r := (Nat.prime_dvd_prime_iff_eq hp hr).mp hpr
            have hc0'_mem : swapPQ p q c0 ∈ leftPush p q A :=
              Finset.mem_union_right _ (Finset.mem_image_of_mem _ hc0D)
            have hc0'_dvd : swapPQ p q c0 ∣ c := by
              refine ⟨q, ?_⟩
              calc c = c0 * r := hc_eq
                _ = (d0 * q) * p := by rw [hc0_qeq, hrp]
                _ = (d0 * p) * q := by ring
                _ = swapPQ p q c0 * q := by rw [hswap_c0]
            have heq := (Finset.mem_filter.mp hcP).2 (swapPQ p q c0) hc0'_mem hc0'_dvd
            have hlt := lt_trans (swapPQ_lt hp hq hpq hc0_pos.ne' hcf0.2.1 hcf0.2.2.1) hc0_lt
            omega
        have hc'_in : swapPQ p q c ∈ A := by
          by_contra hnot
          exact hc_notD (Finset.mem_filter.mpr ⟨hcA, hqc, hpc, hnot⟩)
        obtain ⟨hswap_c, hc_qeq⟩ := swapPQ_squarefree_eq hp hq hpne hc_sq hqc hpc
        have hc'_eq : swapPQ p q c = swapPQ p q c0 * r := by
          have hdiv : c / q = d0 * r := by
            apply Nat.eq_of_mul_eq_mul_right hq.pos
            calc (c / q) * q = c := hc_qeq.symm
              _ = c0 * r := hc_eq
              _ = (d0 * q) * r := by rw [hc0_qeq]
              _ = (d0 * r) * q := by ring
          calc swapPQ p q c = (c / q) * p := hswap_c
            _ = (d0 * r) * p := by rw [hdiv]
            _ = (d0 * p) * r := by ring
            _ = swapPQ p q c0 * r := by rw [hswap_c0]
        obtain ⟨m', hm'P, hm'c'⟩ := primitive_dvd_of_mem hApos hc'_in
        have hm'0 : m' ≠ 0 := hA0 m' (primitive_subset A hm'P)
        by_cases hrm' : r ∣ m'
        · exact le_maxPrimeSetOutside_of_dvd hm'P hr hrm' hm'0 hrS
        · have hcop' : Nat.Coprime m' r := (hr.coprime_iff_not_dvd.mpr hrm').symm
          have hm'c0' : m' ∣ swapPQ p q c0 := hcop'.dvd_of_dvd_mul_right (hc'_eq ▸ hm'c')
          have hc0'_icc : swapPQ p q c0 ∈ Finset.Icc 1 n :=
            Finset.mem_Icc.mpr ⟨swapPQ_pos hp hq hpne hc0_pos.ne' hcf0.2.1 hcf0.2.2.1,
              le_trans (le_of_lt (lt_trans (swapPQ_lt hp hq hpq hc0_pos.ne' hcf0.2.1 hcf0.2.2.1) hc0_lt))
                (Finset.mem_Icc.mp hc_icc).2⟩
          exact absurd (isUpset_of_optimal hopt (primitive_subset A hm'P) hc0'_icc hm'c0') hcf0.2.2.2
      · have hc0A' : c0 ∈ leftPush p q A :=
          Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hc0A, hc0D⟩)
        have heq := (Finset.mem_filter.mp hcP).2 c0 hc0A' ⟨r, hc_eq⟩
        omega
  · -- Case 2: `c = swapPQ p q b` for `b ∈ pushDomain p q A`
    obtain ⟨b, hbD, rfl⟩ := Finset.mem_image.mp hc2
    have hbf := Finset.mem_filter.mp hbD
    have hbA : b ∈ A := hbf.1
    have hb0 : b ≠ 0 := hA0 b hbA
    have hqb : q ∣ b := hbf.2.1
    have hpb : ¬ p ∣ b := hbf.2.2.1
    have hc_notA : swapPQ p q b ∉ A := hbf.2.2.2
    have hb_sq : Squarefree b := squarefree_of_swapPQ_squarefree hp hq hpne hb0 hqb hpb hc_sq
    obtain ⟨hswap_b, hb_qeq⟩ := swapPQ_squarefree_eq hp hq hpne hb_sq hqb hpb
    obtain ⟨m, hmP, hmb⟩ := primitive_dvd_of_mem hApos hbA
    have hm0 : m ≠ 0 := hA0 m (primitive_subset A hmP)
    by_cases hrp : r = p
    · subst hrp
      have hqm : q ∣ m := by
        by_contra hqm_not
        have hcop : Nat.Coprime m q := (hq.coprime_iff_not_dvd.mpr hqm_not).symm
        have hm_bq : m ∣ b / q := hcop.dvd_of_dvd_mul_right (hb_qeq ▸ hmb)
        have hm_c : m ∣ swapPQ r q b := hswap_b ▸ dvd_mul_of_dvd_left hm_bq r
        exact hc_notA (isUpset_of_optimal hopt (primitive_subset A hmP) hc_icc hm_c)
      have hqS : q ∉ S := fun hqS' ↦ hrS (hS hqS')
      exact le_trans (le_of_lt hpq) (le_maxPrimeSetOutside_of_dvd hmP hq hqm hm0 hqS)
    · have hrbq : r ∣ b / q := by
        rw [hswap_b] at hrc
        rcases hr.dvd_mul.mp hrc with h1 | h2
        · exact h1
        · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).mp h2) hrp
      have hrb : r ∣ b := hb_qeq ▸ dvd_mul_of_dvd_left hrbq q
      have hrq : r ≠ q := by
        rintro rfl
        exact (Nat.squarefree_iff_prime_squarefree.mp hb_sq) r hr
          (hb_qeq ▸ mul_dvd_mul_right hrbq r)
      by_cases hrm : r ∣ m
      · exact le_maxPrimeSetOutside_of_dvd hmP hr hrm hm0 hrS
      · set b0 := b / r
        have hb_eq : b = b0 * r := (Nat.div_mul_cancel hrb).symm
        have hcop_mr : Nat.Coprime m r := (hr.coprime_iff_not_dvd.mpr hrm).symm
        have hmb0 : m ∣ b0 := hcop_mr.dvd_of_dvd_mul_right (hb_eq ▸ hmb)
        have hb0_pos : 0 < b0 := Nat.pos_of_ne_zero fun h0 ↦ hb0 (by rw [hb_eq, h0, zero_mul])
        have hb0_lt : b0 < b := by
          have h1 : 1 < r := hr.one_lt
          nlinarith [hb_eq]
        have hb_icc := Finset.mem_Icc.mp (hopt.1.1 hbA)
        have hb0_icc : b0 ∈ Finset.Icc 1 n :=
          Finset.mem_Icc.mpr ⟨hb0_pos, le_trans (le_of_lt hb0_lt) hb_icc.2⟩
        have hb0A : b0 ∈ A := isUpset_of_optimal hopt (primitive_subset A hmP) hb0_icc hmb0
        have hqb0 : q ∣ b0 := by
          have hcop_qr : Nat.Coprime q r := hq.coprime_iff_not_dvd.mpr (fun h ↦
            hrq ((Nat.prime_dvd_prime_iff_eq hq hr).mp h).symm)
          exact hcop_qr.dvd_of_dvd_mul_right (hb_eq ▸ hqb)
        have hpb0 : ¬ p ∣ b0 := fun h ↦ hpb (hb_eq ▸ dvd_mul_of_dvd_left h r)
        have hb0_sq : Squarefree b0 := hb_sq.squarefree_of_dvd ⟨r, hb_eq⟩
        obtain ⟨hswap_b0, hb0_qeq⟩ := swapPQ_squarefree_eq hp hq hpne hb0_sq hqb0 hpb0
        set e0 := b0 / q
        have hswap_eq : swapPQ p q b = swapPQ p q b0 * r := by
          have hdiv : b / q = e0 * r := by
            apply Nat.eq_of_mul_eq_mul_right hq.pos
            calc (b / q) * q = b := hb_qeq.symm
              _ = b0 * r := hb_eq
              _ = (e0 * q) * r := by rw [hb0_qeq]
              _ = (e0 * r) * q := by ring
          calc swapPQ p q b = (b / q) * p := hswap_b
            _ = (e0 * r) * p := by rw [hdiv]
            _ = (e0 * p) * r := by ring
            _ = swapPQ p q b0 * r := by rw [hswap_b0]
        by_cases hb0D : b0 ∈ pushDomain p q A
        · have hb0'_mem : swapPQ p q b0 ∈ leftPush p q A :=
            Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb0D)
          have heq := (Finset.mem_filter.mp hcP).2 (swapPQ p q b0) hb0'_mem ⟨r, hswap_eq⟩
          have hpos' := swapPQ_pos hp hq hpne hb0_pos.ne' hqb0 hpb0
          have h1 : 1 < r := hr.one_lt
          nlinarith [hswap_eq, heq, hpos', h1]
        · have hb0'_in : swapPQ p q b0 ∈ A := by
            by_contra hnot
            exact hb0D (Finset.mem_filter.mpr ⟨hb0A, hqb0, hpb0, hnot⟩)
          exact absurd (isUpset_of_optimal hopt hb0'_in hc_icc ⟨r, hswap_eq⟩) hc_notA

lemma leftPush_maxPrimeSet_le {n p q : ℕ} {Q A : Finset ℕ}
    (hQ : ∀ r ∈ Q, r.Prime)
    (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hallow : q ∉ Q ∨ (p ∈ Q ∧ q ∈ Q))
    (hopt : IsQOptimal n Q A) :
    maxPrimeSet (primitive (leftPush p q A)) ≤ maxPrimeSet (primitive A) := by
  have h1 : ∀ G : Finset ℕ, maxPrimeSet G = maxPrimeSetOutside ∅ G := by
    intro G
    apply Finset.sup_congr rfl
    intro m _
    simp [maxPrime, maxPrimeOutside]
  rw [h1, h1]
  exact leftPush_maxPrimeSetOutside_le hQ hp hq hpq hallow (by simp) hopt

/-! ### Universal Lemma 1: Existence of an optimal left-compressed set preserving any push-invariant -/

theorem exists_optimal_compressed_of_prop {n : ℕ} {Q : Finset ℕ}
    (hQ : ∀ r ∈ Q, r.Prime)
    (P : Finset ℕ → Prop)
    (hP_ex : ∃ A, IsQOptimal n Q A ∧ P A)
    (hP_push : ∀ A p q, IsQOptimal n Q A → P A → p.Prime → q.Prime → p < q →
      (q ∉ Q ∨ (p ∈ Q ∧ q ∈ Q)) → P (leftPush p q A)) :
    ∃ A, IsQOptimal n Q A ∧ P A ∧ IsLeftCompressed Q A := by
  classical
  let candidates : Finset (Finset ℕ) :=
    (Finset.Icc 1 n).powerset.filter fun A ↦ IsQOptimal n Q A ∧ P A
  have hne : candidates.Nonempty := by
    obtain ⟨A, hopt, hPA⟩ := hP_ex
    exact ⟨A, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hopt.1.1, hopt, hPA⟩⟩
  obtain ⟨A, hAmem, hAmin⟩ := Finset.exists_min_image candidates (fun B ↦ ∑ x ∈ B, x) hne
  have hAopt : IsQOptimal n Q A := (Finset.mem_filter.mp hAmem).2.1
  have hPA : P A := (Finset.mem_filter.mp hAmem).2.2
  refine ⟨A, hAopt, hPA, ?_⟩
  intro p q hp hq hpq hallow b hb hqb hpb
  by_contra hswap_not
  have hDne : (pushDomain p q A).Nonempty :=
    ⟨b, Finset.mem_filter.mpr ⟨hb, hqb, hpb, hswap_not⟩⟩
  have hA0 : ∀ a ∈ A, a ≠ 0 := fun a ha ↦ by
    have := (Finset.mem_Icc.mp (hAopt.1.1 ha)).1; omega
  have hopt' : IsQOptimal n Q (leftPush p q A) := leftPush_isQOptimal hQ hp hq hpq hallow hAopt
  have hP' : P (leftPush p q A) := hP_push A p q hAopt hPA hp hq hpq hallow
  have hmem' : leftPush p q A ∈ candidates :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hopt'.1.1, hopt', hP'⟩
  have hle := hAmin (leftPush p q A) hmem'
  have hlt := leftPush_sum_lt hp hq hpq hA0 hDne
  omega

end JSP000428
