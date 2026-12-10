import Mathlib

open Finset

namespace JSP000428

/-! ### Elementary Chebyshev prime-counting inequalities (zero Rosser-Schoenfeld)

We prove two elementary inequalities directly from Mathlib's `Chebyshev.pi_ge` and
`Chebyshev.theta_le_log4_mul_x`:
1. `three_mul_primeCounting_le`: for `31 ≤ p ≤ x`, `3 * π(x) ≤ π(p * x)`.
2. `two_mul_primeCounting_le`: for `11 ≤ p` and `11 ≤ x`, `2 * π(x) ≤ π(p * x)`.
-/

lemma log_le_div_exp_one {u : ℝ} (hu : 0 < u) : Real.log u ≤ u / Real.exp 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu (Real.exp_pos 1))
  rw [Real.log_div hu.ne' (Real.exp_pos 1).ne', Real.log_exp] at h
  linarith

lemma log_le_of_mul_const {u c : ℝ} (hu : 0 < u) (hc : 0 < c) :
    Real.log u ≤ u / c - 1 + Real.log c := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hc)
  rw [Real.log_div hu.ne' hc.ne'] at h
  linarith

/-- Cutting Chebyshev's `θ(x) ≤ log 4 * x` at any threshold `1 < y ≤ x`. -/
lemma primeCounting_le_of_cut {x y : ℝ} (hy1 : 1 < y) (hyx : y ≤ x) :
    (Nat.primeCounting ⌊x⌋₊ : ℝ) ≤ y + Real.log 4 * x / Real.log y := by
  have hx0 : 0 ≤ x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hlogy_pos : 0 < Real.log y := Real.log_pos hy1
  let S := (Finset.Icc 1 ⌊x⌋₊).filter Nat.Prime
  let S1 := S.filter (· ≤ ⌊y⌋₊)
  let S2 := S.filter (fun p ↦ ¬ p ≤ ⌊y⌋₊)
  have hpi_eq : Nat.primeCounting ⌊x⌋₊ = S.card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
    congr 1
    ext p
    simp only [S, Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hp_lt, hp⟩
      exact ⟨⟨hp.one_lt.le, Nat.lt_succ_iff.mp hp_lt⟩, hp⟩
    · rintro ⟨⟨_, hp_le⟩, hp⟩
      exact ⟨Nat.lt_succ_iff.mpr hp_le, hp⟩
  have hcard_split : S.card = S1.card + S2.card :=
    (Finset.card_filter_add_card_filter_not (s := S) (p := (· ≤ ⌊y⌋₊))).symm
  have hS1_le : (S1.card : ℝ) ≤ y := by
    have hsub : S1 ⊆ Finset.Icc 1 ⌊y⌋₊ := by
      intro p hp
      have hf := Finset.mem_filter.mp hp
      have hS := Finset.mem_filter.mp hf.1
      exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hS.1).1, hf.2⟩
    have hle : S1.card ≤ ⌊y⌋₊ := by
      calc S1.card ≤ (Finset.Icc 1 ⌊y⌋₊).card := Finset.card_le_card hsub
        _ = ⌊y⌋₊ := by simp
    exact le_trans (Nat.cast_le.mpr hle) (Nat.floor_le hy0)
  have hS2_le : (S2.card : ℝ) * Real.log y ≤ Real.log 4 * x := by
    have hsum1 : (S2.card : ℝ) * Real.log y ≤ ∑ p ∈ S2, Real.log p := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      apply Finset.sum_le_sum
      intro p hp
      have hf := Finset.mem_filter.mp hp
      have hgt : ⌊y⌋₊ < p := Nat.lt_of_not_ge hf.2
      have hyp : y < (p : ℝ) := (Nat.floor_lt hy0).mp hgt
      exact Real.log_le_log (by linarith) hyp.le
    have hsum2 : ∑ p ∈ S2, Real.log p ≤ ∑ p ∈ S, Real.log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      have hp_prime := (Finset.mem_filter.mp hp).2
      exact Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le)
    have htheta_eq : ∑ p ∈ S, Real.log p = Chebyshev.theta x := by
      rw [Chebyshev.theta_eq_sum_Icc]
      apply Finset.sum_congr _ (fun _ _ ↦ rfl)
      ext p
      simp only [S, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨⟨Nat.zero_le p, hle⟩, hp⟩,
             fun ⟨⟨_, hle⟩, hp⟩ ↦ ⟨⟨hp.one_lt.le, hle⟩, hp⟩⟩
    calc (S2.card : ℝ) * Real.log y ≤ ∑ p ∈ S2, Real.log p := hsum1
      _ ≤ ∑ p ∈ S, Real.log p := hsum2
      _ = Chebyshev.theta x := htheta_eq
      _ ≤ Real.log 4 * x := Chebyshev.theta_le_log4_mul_x hx0
  have hS2_div : (S2.card : ℝ) ≤ Real.log 4 * x / Real.log y :=
    (le_div_iff₀ hlogy_pos).mpr hS2_le
  rw [hpi_eq, hcard_split, Nat.cast_add]
  linarith

lemma log_four_eq : Real.log 4 = 2 * Real.log 2 := by
  have : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [this, Real.log_pow]
  norm_num

/-! ### Part 1: `3 * π(x) ≤ π(p * x)` for `31 ≤ p ≤ x` -/

theorem three_mul_primeCounting_le {p x : ℕ} (hp : 31 ≤ p) (hx : p ≤ x) :
    3 * Nat.primeCounting x ≤ Nat.primeCounting (p * x) := by
  have hx31 : 31 ≤ x := le_trans hp hx
  have hxR : (31 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx31
  have hpR : (31 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hpxR : (p : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  have hub : (Nat.primeCounting x : ℝ) ≤ Real.sqrt x + 4 * Real.log 2 * x / Real.log x := by
    have h1 := primeCounting_le_of_cut (x := (x : ℝ)) (y := Real.sqrt x)
      (by rw [Real.lt_sqrt (by norm_num)]; linarith)
      (Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩)
    rw [Nat.floor_natCast, log_four_eq, Real.log_sqrt hx_pos.le] at h1
    have hdiv : 2 * Real.log 2 * (x : ℝ) / (Real.log (x : ℝ) / 2) =
        4 * Real.log 2 * (x : ℝ) / Real.log (x : ℝ) := by ring
    linarith
  have hlb := Chebyshev.pi_ge (p * x)
  have hpx_gt1 : (1 : ℝ) < ((p * x : ℕ) : ℝ) := by
    push_cast; nlinarith
  have hlogpx_pos : 0 < Real.log ((p * x : ℕ) : ℝ) := Real.log_pos hpx_gt1
  have hlogpx_le : Real.log ((p * x : ℕ) : ℝ) ≤ 2 * Real.log (x : ℝ) := by
    have hle : ((p * x : ℕ) : ℝ) ≤ (x : ℝ) ^ 2 := by push_cast; nlinarith
    calc Real.log ((p * x : ℕ) : ℝ) ≤ Real.log ((x : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) hle
      _ = 2 * Real.log (x : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog2_lb : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 < (6932 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
  set s := Real.sqrt (x : ℝ)
  have hs_sq : s ^ 2 = (x : ℝ) := Real.sq_sqrt hx_pos.le
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hx_pos
  have hs_ge : (5.5 : ℝ) ≤ s := by
    rw [Real.le_sqrt (by norm_num) hx_pos.le]; linarith
  have hlogx_ub : Real.log (x : ℝ) ≤ s / 4 - 2 + 6 * Real.log 2 := by
    have h1 := log_le_of_mul_const hs_pos (by norm_num : (0 : ℝ) < 8)
    have h8 : Real.log 8 = 3 * Real.log 2 := by
      have : (8 : ℝ) = 2 ^ 3 := by norm_num
      rw [this, Real.log_pow]; norm_num
    have h2 : Real.log (x : ℝ) = 2 * Real.log s := by
      rw [← hs_sq, Real.log_pow]; norm_num
    linarith
  have hlogpx1_ub : Real.log (((p * x : ℕ) : ℝ) + 1) ≤ 2 * Real.log (x : ℝ) + Real.log 2 := by
    have hle : ((p * x : ℕ) : ℝ) + 1 ≤ 2 * (x : ℝ) ^ 2 := by push_cast; nlinarith
    calc Real.log (((p * x : ℕ) : ℝ) + 1) ≤ Real.log (2 * (x : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) hle
      _ = Real.log 2 + Real.log ((x : ℝ) ^ 2) :=
          Real.log_mul (by norm_num) (by positivity)
      _ = 2 * Real.log (x : ℝ) + Real.log 2 := by rw [Real.log_pow]; ring
  have hmain : (3 * (s + 4 * Real.log 2 * x / Real.log x)) * (2 * Real.log x) ≤
      ((p * x : ℕ) : ℝ) * Real.log 2 - Real.log (((p * x : ℕ) : ℝ) + 1) := by
    have hsimp : (3 * (s + 4 * Real.log 2 * (x : ℝ) / Real.log (x : ℝ))) * (2 * Real.log (x : ℝ)) =
        6 * s * Real.log (x : ℝ) + 24 * Real.log 2 * (x : ℝ) := by
      field_simp [hlogx_pos.ne']; ring
    rw [hsimp]
    have hpx_ge : (31 : ℝ) * (x : ℝ) ≤ ((p * x : ℕ) : ℝ) := by push_cast; nlinarith
    have hmul1 : 6 * s * Real.log (x : ℝ) ≤ 6 * s * (s / 4 - 2 + 6 * Real.log 2) :=
      mul_le_mul_of_nonneg_left hlogx_ub (by linarith)
    nlinarith [hs_sq, hs_ge, hlog2_lb, hlog2_ub, hlogx_ub, hlogpx1_ub, hpx_ge, hmul1]
  have hpi_real : (3 * Nat.primeCounting x : ℝ) ≤ (Nat.primeCounting (p * x) : ℝ) := by
    have hnum_nonneg : 0 ≤ ((p * x : ℕ) : ℝ) * Real.log 2 - Real.log (((p * x : ℕ) : ℝ) + 1) := by
      have hpos_lhs : 0 ≤ (3 * (s + 4 * Real.log 2 * (x : ℝ) / Real.log (x : ℝ))) * (2 * Real.log (x : ℝ)) := by
        positivity
      linarith
    have hstep1 : 3 * (s + 4 * Real.log 2 * (x : ℝ) / Real.log (x : ℝ)) ≤
        (((p * x : ℕ) : ℝ) * Real.log 2 - Real.log (((p * x : ℕ) : ℝ) + 1)) / (2 * Real.log (x : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr hmain
    have hstep2 : (((p * x : ℕ) : ℝ) * Real.log 2 - Real.log (((p * x : ℕ) : ℝ) + 1)) / (2 * Real.log (x : ℝ)) ≤
        (((p * x : ℕ) : ℝ) * Real.log 2 - Real.log (((p * x : ℕ) : ℝ) + 1)) / Real.log ((p * x : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hnum_nonneg hlogpx_pos hlogpx_le
    have hlb' : (((p * x : ℕ) : ℝ) * Real.log 2 - Real.log (((p * x : ℕ) : ℝ) + 1)) /
        Real.log ((p * x : ℕ) : ℝ) ≤ (Nat.primeCounting (p * x) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hlb
    linarith
  exact_mod_cast hpi_real

/-! ### Part 2: `2 * π(x) ≤ π(11 * x)` for `x ≥ 1000` (analytic) and `11 ≤ x ≤ 1000` (4-step ladder) -/

lemma two_mul_primeCounting_le_eleven_large {x : ℕ} (hx : 1000 ≤ x) :
    2 * Nat.primeCounting x ≤ Nat.primeCounting (11 * x) := by
  have hxR : (1000 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx
  have hx_pos : (0 : ℝ) < x := by linarith
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by linarith)
  set s2 := Real.sqrt (x : ℝ)
  set s4 := Real.sqrt s2
  set t := Real.sqrt s4
  have hs2_pos : 0 < s2 := Real.sqrt_pos.mpr hx_pos
  have hs4_pos : 0 < s4 := Real.sqrt_pos.mpr hs2_pos
  have ht_pos : 0 < t := Real.sqrt_pos.mpr hs4_pos
  have ht2 : t ^ 2 = s4 := Real.sq_sqrt hs4_pos.le
  have hs42 : s4 ^ 2 = s2 := Real.sq_sqrt hs2_pos.le
  have hs22 : s2 ^ 2 = (x : ℝ) := Real.sq_sqrt hx_pos.le
  have ht8 : t ^ 8 = (x : ℝ) := by
    calc t ^ 8 = ((t ^ 2) ^ 2) ^ 2 := by ring
      _ = (s4 ^ 2) ^ 2 := by rw [ht2]
      _ = s2 ^ 2 := by rw [hs42]
      _ = x := hs22
  have ht2_ge : (11 / 2 : ℝ) ≤ t ^ 2 := by
    rw [ht2]
    have h1 : (11 / 2 : ℝ) ^ 2 ≤ s2 := by
      rw [Real.le_sqrt (by norm_num) hx_pos.le]; norm_num; linarith
    exact Real.le_sqrt_of_sq_le h1
  have ht_ge2 : (2 : ℝ) ≤ t := by nlinarith [ht2_ge, ht_pos]
  set y := t ^ 5
  have hy_gt1 : 1 < y := by
    have : (1 : ℝ) < t := by linarith
    exact one_lt_pow₀ this (by norm_num)
  have hy_le_x : y ≤ (x : ℝ) := by
    rw [← ht8]
    have ht1 : (1 : ℝ) ≤ t := by linarith
    exact pow_le_pow_right₀ ht1 (by norm_num)
  have hlogy : Real.log y = (5 / 8 : ℝ) * Real.log (x : ℝ) := by
    have h1 : Real.log y = 5 * Real.log t := by rw [Real.log_pow]; norm_num
    have h2 : Real.log (x : ℝ) = 8 * Real.log t := by rw [← ht8, Real.log_pow]; norm_num
    linarith
  have hub : (Nat.primeCounting x : ℝ) ≤ y + (16 / 5 : ℝ) * Real.log 2 * x / Real.log x := by
    have h1 := primeCounting_le_of_cut hy_gt1 hy_le_x
    rw [Nat.floor_natCast, log_four_eq, hlogy] at h1
    have hdiv : 2 * Real.log 2 * (x : ℝ) / ((5 / 8 : ℝ) * Real.log (x : ℝ)) =
        (16 / 5 : ℝ) * Real.log 2 * (x : ℝ) / Real.log (x : ℝ) := by ring
    linarith
  have hlog11x_le : Real.log ((11 * x : ℕ) : ℝ) ≤ (27 / 20 : ℝ) * Real.log (x : ℝ) := by
    have hpow : (11 : ℝ) ^ 20 ≤ (x : ℝ) ^ 7 := by
      have h1 : (11 : ℝ) ^ 20 ≤ (1000 : ℝ) ^ 7 := by norm_num
      exact le_trans h1 (pow_le_pow_left₀ (by norm_num) hxR 7)
    have hlog11 : 20 * Real.log 11 ≤ 7 * Real.log (x : ℝ) := by
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Real.log_pow, Real.log_pow] at h1
      push_cast at h1; linarith
    have hmul : Real.log ((11 * x : ℕ) : ℝ) = Real.log 11 + Real.log (x : ℝ) := by
      push_cast; exact Real.log_mul (by norm_num) hx_pos.ne'
    linarith
  have hlog11x_pos : 0 < Real.log ((11 * x : ℕ) : ℝ) :=
    Real.log_pos (by push_cast; linarith)
  have hexp1 : (2718 / 1000 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hlog2_lb : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 < (6932 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlogt_ub : Real.log t ≤ t / (2718 / 1000 : ℝ) := by
    have h1 := log_le_div_exp_one ht_pos
    have h2 : t / Real.exp 1 ≤ t / (2718 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left ht_pos.le (by norm_num) hexp1.le
    linarith
  have hlogx_ub : Real.log (x : ℝ) ≤ 8 * (t / (2718 / 1000 : ℝ)) := by
    have h2 : Real.log (x : ℝ) = 8 * Real.log t := by rw [← ht8, Real.log_pow]; norm_num
    linarith
  have hlog11x1_ub : Real.log (((11 * x : ℕ) : ℝ) + 1) ≤ 4 * Real.log 2 + 8 * (t / (2718 / 1000 : ℝ)) := by
    have hle : ((11 * x : ℕ) : ℝ) + 1 ≤ 16 * (x : ℝ) := by push_cast; linarith
    calc Real.log (((11 * x : ℕ) : ℝ) + 1) ≤ Real.log (16 * (x : ℝ)) :=
          Real.log_le_log (by positivity) hle
      _ = Real.log 16 + Real.log (x : ℝ) := Real.log_mul (by norm_num) hx_pos.ne'
      _ = 4 * Real.log 2 + Real.log (x : ℝ) := by
          have : (16 : ℝ) = 2 ^ 4 := by norm_num
          rw [this, Real.log_pow]; norm_num
      _ ≤ 4 * Real.log 2 + 8 * (t / (2718 / 1000 : ℝ)) := by linarith
  have ht6_le : t ^ 6 ≤ (2 / 11 : ℝ) * (x : ℝ) := by
    have h1 : t ^ 6 * (11 / 2 : ℝ) ≤ t ^ 6 * t ^ 2 :=
      mul_le_mul_of_nonneg_left ht2_ge (by positivity)
    have h2 : t ^ 6 * t ^ 2 = (x : ℝ) := by rw [← ht8]; ring
    linarith
  have ht_le_x : t ≤ (1 / 128 : ℝ) * (x : ℝ) := by
    have h1 : (128 : ℝ) * t ≤ t ^ 8 := by
      have hpow : (2 : ℝ) ^ 7 ≤ t ^ 7 := pow_le_pow_left₀ (by norm_num) ht_ge2 7
      have : (128 : ℝ) = 2 ^ 7 := by norm_num
      nlinarith
    linarith [ht8]
  have hmain : (2 * (y + (16 / 5 : ℝ) * Real.log 2 * x / Real.log x)) * ((27 / 20 : ℝ) * Real.log x) ≤
      ((11 * x : ℕ) : ℝ) * Real.log 2 - Real.log (((11 * x : ℕ) : ℝ) + 1) := by
    have hsimp : (2 * (y + (16 / 5 : ℝ) * Real.log 2 * (x : ℝ) / Real.log (x : ℝ))) *
        ((27 / 20 : ℝ) * Real.log (x : ℝ)) =
        (27 / 10 : ℝ) * (y * Real.log (x : ℝ)) + (216 / 25 : ℝ) * ((x : ℝ) * Real.log 2) := by
      field_simp [hlogx_pos.ne']; ring
    rw [hsimp]
    have hy_logx : y * Real.log (x : ℝ) ≤ (8 / (2718 / 1000 : ℝ) : ℝ) * t ^ 6 := by
      calc y * Real.log (x : ℝ) ≤ y * (8 * (t / (2718 / 1000 : ℝ))) :=
            mul_le_mul_of_nonneg_left hlogx_ub (by positivity)
        _ = (8 / (2718 / 1000 : ℝ) : ℝ) * t ^ 6 := by dsimp [y]; ring
    have hy_x : y * Real.log (x : ℝ) ≤ (8 / (2718 / 1000 : ℝ) : ℝ) * ((2 / 11 : ℝ) * (x : ℝ)) := by
      linarith [hy_logx, ht6_le]
    have hxlog2 : (6931 / 10000 : ℝ) * (x : ℝ) ≤ (x : ℝ) * Real.log 2 := by nlinarith [hx_pos, hlog2_lb]
    have h11x : ((11 * x : ℕ) : ℝ) = 11 * (x : ℝ) := by push_cast; ring
    have h11assoc : 11 * (x : ℝ) * Real.log 2 = 11 * ((x : ℝ) * Real.log 2) := by ring
    rw [h11x] at hlog11x1_ub ⊢
    rw [h11assoc]
    linarith [hy_x, ht_le_x, hlog11x1_ub, hxlog2, hlog2_ub, hxR]
  have hlb := Chebyshev.pi_ge (11 * x)
  have hpi_real : (2 * Nat.primeCounting x : ℝ) ≤ (Nat.primeCounting (11 * x) : ℝ) := by
    have hnum_nonneg : 0 ≤ ((11 * x : ℕ) : ℝ) * Real.log 2 - Real.log (((11 * x : ℕ) : ℝ) + 1) := by
      have hpos_lhs : 0 ≤ (2 * (y + (16 / 5 : ℝ) * Real.log 2 * (x : ℝ) / Real.log (x : ℝ))) *
          ((27 / 20 : ℝ) * Real.log (x : ℝ)) := by positivity
      linarith
    have hstep1 : 2 * (y + (16 / 5 : ℝ) * Real.log 2 * (x : ℝ) / Real.log (x : ℝ)) ≤
        (((11 * x : ℕ) : ℝ) * Real.log 2 - Real.log (((11 * x : ℕ) : ℝ) + 1)) / ((27 / 20 : ℝ) * Real.log (x : ℝ)) :=
      (le_div_iff₀ (by positivity)).mpr hmain
    have hstep2 : (((11 * x : ℕ) : ℝ) * Real.log 2 - Real.log (((11 * x : ℕ) : ℝ) + 1)) / ((27 / 20 : ℝ) * Real.log (x : ℝ)) ≤
        (((11 * x : ℕ) : ℝ) * Real.log 2 - Real.log (((11 * x : ℕ) : ℝ) + 1)) / Real.log ((11 * x : ℕ) : ℝ) :=
      div_le_div_of_nonneg_left hnum_nonneg hlog11x_pos hlog11x_le
    have hlb' : (((11 * x : ℕ) : ℝ) * Real.log 2 - Real.log (((11 * x : ℕ) : ℝ) + 1)) /
        Real.log ((11 * x : ℕ) : ℝ) ≤ (Nat.primeCounting (11 * x) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using hlb
    linarith
  exact_mod_cast hpi_real

/-! ### 4-step finite ladder for `11 ≤ x < 1000` (depth-10 binary tree counter, zero `native_decide`) -/

private def sieve31 (n : ℕ) : Bool :=
  (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19 ||
   n == 23 || n == 29 || n == 31) ||
  (n ≥ 2 && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
   n % 13 != 0 && n % 17 != 0 && n % 19 != 0 && n % 23 != 0 && n % 29 != 0 && n % 31 != 0)

private def sieve19 (n : ℕ) : Bool :=
  (n == 2 || n == 3 || n == 5 || n == 7 || n == 11 || n == 13 || n == 17 || n == 19) ||
  (n ≥ 2 && n % 2 != 0 && n % 3 != 0 && n % 5 != 0 && n % 7 != 0 && n % 11 != 0 &&
   n % 13 != 0 && n % 17 != 0 && n % 19 != 0)

private lemma prime_imp_sieve31 {p : ℕ} (hp : p.Prime) : sieve31 p = true := by
  unfold sieve31
  by_cases hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨
      p = 23 ∨ p = 29 ∨ p = 31
  · rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · have hnd : ∀ q : ℕ, q.Prime → p ≠ q → p % q ≠ 0 := fun q hq hne hd ↦
      hne ((Nat.prime_dvd_prime_iff_eq hq hp).mp (Nat.dvd_of_mod_eq_zero hd)).symm
    have h2 : p % 2 = 1 := by have := hnd 2 (by norm_num) (by tauto); omega
    have h3 : p % 3 ≠ 0 := hnd 3 (by norm_num) (by tauto)
    have h5 : p % 5 ≠ 0 := hnd 5 (by norm_num) (by tauto)
    have h7 : p % 7 ≠ 0 := hnd 7 (by norm_num) (by tauto)
    have h11 : p % 11 ≠ 0 := hnd 11 (by norm_num) (by tauto)
    have h13 : p % 13 ≠ 0 := hnd 13 (by norm_num) (by tauto)
    have h17 : p % 17 ≠ 0 := hnd 17 (by norm_num) (by tauto)
    have h19 : p % 19 ≠ 0 := hnd 19 (by norm_num) (by tauto)
    have h23 : p % 23 ≠ 0 := hnd 23 (by norm_num) (by tauto)
    have h29 : p % 29 ≠ 0 := hnd 29 (by norm_num) (by tauto)
    have h31 : p % 31 ≠ 0 := hnd 31 (by norm_num) (by tauto)
    have hge2 : 2 ≤ p := hp.two_le
    simp [hge2, h2, h3, h5, h7, h11, h13, h17, h19, h23, h29, h31]

private lemma sieve19_imp_prime {n : ℕ} (hle : n ≤ 440) (hs : sieve19 n = true) : n.Prime := by
  unfold sieve19 at hs
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, bne_iff_ne, decide_eq_true_eq] at hs
  rcases hs with (((((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) | rfl) |
      ⟨⟨⟨⟨⟨⟨⟨⟨hge2, h2⟩, h3⟩, h5⟩, h7⟩, h11⟩, h13⟩, h17⟩, h19⟩
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · norm_num
  · rw [Nat.prime_def_lt]
    refine ⟨by omega, ?_⟩
    intro d hdlt hd
    by_contra hd1
    have hdn : d ≠ n := ne_of_lt hdlt
    have hmin_le : min d (n / d) ≤ 20 := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
      by_contra hgt
      have h1 : 21 ≤ d := by omega
      have h2 : 21 ≤ n / d := by omega
      have h3 : 441 ≤ d * (n / d) := by nlinarith
      omega
    have hmin_gt1 : 1 < min d (n / d) := by
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
      have hq_ne1 : n / d ≠ 1 := by
        intro h1; rw [h1, mul_one] at hmul; exact hdn hmul
      have hq_pos : 0 < n / d := Nat.pos_of_ne_zero (fun h0 ↦ by rw [h0, mul_zero] at hmul; omega)
      omega
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (by omega : min d (n / d) ≠ 1)
    have hp_le : p ≤ 20 := le_trans (Nat.le_of_dvd (by omega) hpd) hmin_le
    have hpn : p ∣ n := by
      rcases le_total d (n / d) with hle' | hle'
      · rw [min_eq_left hle'] at hpd; exact dvd_trans hpd hd
      · rw [min_eq_right hle'] at hpd; exact dvd_trans hpd (Nat.div_dvd_of_dvd hd)
    have hpm : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
    have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
      have := hp.two_le
      interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr (Or.inl rfl))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))) | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) | (exfalso; exact absurd hp (by decide))
    rcases hp_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- Binary divide-and-conquer counter on `[lo, lo + 2^d)`: recursion depth is ONLY `d`! -/
private def countBoolPow2 (f : ℕ → Bool) : ℕ → ℕ → ℕ
  | 0, lo => if f lo then 1 else 0
  | d + 1, lo => countBoolPow2 f d lo + countBoolPow2 f d (lo + 2 ^ d)

private lemma countBoolPow2_eq_card (f : ℕ → Bool) (d lo : ℕ) :
    countBoolPow2 f d lo = ((Finset.Ico lo (lo + 2 ^ d)).filter (fun m ↦ f m = true)).card := by
  induction d generalizing lo with
  | zero =>
    simp only [countBoolPow2, pow_zero, Nat.Ico_succ_singleton, Finset.filter_singleton]
    split_ifs <;> simp
  | succ d ih =>
    simp only [countBoolPow2]
    rw [ih lo, ih (lo + 2 ^ d)]
    have hpow : lo + 2 ^ (d + 1) = lo + 2 ^ d + 2 ^ d := by ring
    rw [hpow]
    have hunion : Finset.Ico lo (lo + 2 ^ d + 2 ^ d) =
        Finset.Ico lo (lo + 2 ^ d) ∪ Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d) :=
      (Finset.Ico_union_Ico_eq_Ico (Nat.le_add_right _ _) (Nat.le_add_right _ _)).symm
    have hdisj : Disjoint ((Finset.Ico lo (lo + 2 ^ d)).filter (fun m ↦ f m = true))
        ((Finset.Ico (lo + 2 ^ d) (lo + 2 ^ d + 2 ^ d)).filter (fun m ↦ f m = true)) :=
      Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint hdisj]

private lemma primeCounting_le_countBoolPow2 {N d : ℕ} (hNd : N < 2 ^ d) :
    Nat.primeCounting N ≤ countBoolPow2 (fun m ↦ decide (m ≤ N) && sieve31 m) d 0 := by
  rw [countBoolPow2_eq_card, zero_add, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro p hp
  have hf := Finset.mem_filter.mp hp
  have hp_le : p ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hf.1)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le p, lt_of_le_of_lt hp_le hNd⟩,
    by simp [hp_le, prime_imp_sieve31 hf.2]⟩

private lemma countBoolPow2_le_primeCounting {N d : ℕ} (hN : N ≤ 440) :
    countBoolPow2 (fun m ↦ decide (m ≤ N) && sieve19 m) d 0 ≤ Nat.primeCounting N := by
  rw [countBoolPow2_eq_card, zero_add, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  apply Finset.card_le_card
  intro p hp
  have hf := Finset.mem_filter.mp hp
  have hcond := Bool.and_eq_true_iff.mp hf.2
  have hp_le : p ≤ N := of_decide_eq_true hcond.1
  exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hp_le),
    sieve19_imp_prime (le_trans hp_le hN) hcond.2⟩

private lemma primeCounting_le_39 : Nat.primeCounting 39 ≤ 12 :=
  le_trans (primeCounting_le_countBoolPow2 (d := 6) (by omega)) (by decide)

private lemma primeCounting_le_149 : Nat.primeCounting 149 ≤ 35 :=
  le_trans (primeCounting_le_countBoolPow2 (d := 8) (by omega)) (by decide)

private lemma primeCounting_le_379 : Nat.primeCounting 379 ≤ 75 :=
  le_trans (primeCounting_le_countBoolPow2 (d := 9) (by omega)) (by decide)

private lemma primeCounting_le_1000 : Nat.primeCounting 1000 ≤ 168 :=
  le_trans (primeCounting_le_countBoolPow2 (d := 10) (by omega)) (by decide)

private lemma primeCounting_ge_121 : 24 ≤ Nat.primeCounting 121 :=
  le_trans (by decide : 24 ≤ countBoolPow2 (fun m ↦ decide (m ≤ 121) && sieve19 m) 7 0)
    (countBoolPow2_le_primeCounting (by omega))

private lemma primeCounting_ge_440 : 70 ≤ Nat.primeCounting 440 :=
  le_trans (by decide : 70 ≤ countBoolPow2 (fun m ↦ decide (m ≤ 440) && sieve19 m) 9 0)
    (countBoolPow2_le_primeCounting le_rfl)

private lemma primeCounting_ge_1650 : 150 ≤ Nat.primeCounting 1650 := by
  have hlb := Chebyshev.pi_ge 1650
  have h1651 : ((1650 : ℕ) : ℝ) + 1 = (1651 : ℝ) := by norm_num
  have h1650 : ((1650 : ℕ) : ℝ) = (1650 : ℝ) := by norm_num
  rw [h1651, h1650] at hlb
  have hlog2_lb : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 < (6932 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog1651 : Real.log (1651 : ℝ) ≤ (43 / 4 : ℝ) * Real.log 2 := by
    have h1 : (1651 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 43 := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2; norm_num at h2 ⊢; linarith
  have hlog1650 : Real.log (1650 : ℝ) ≤ (43 / 4 : ℝ) * Real.log 2 :=
    le_trans (Real.log_le_log (by norm_num) (by norm_num)) hlog1651
  have hlog1650_pos : 0 < Real.log (1650 : ℝ) := Real.log_pos (by norm_num)
  have hreal : (149 : ℝ) < (Nat.primeCounting 1650 : ℝ) := by
    have h1 : (149 : ℝ) * Real.log (1650 : ℝ) < (1650 : ℝ) * Real.log 2 - Real.log (1651 : ℝ) := by
      nlinarith
    have h2 : (149 : ℝ) < ((1650 : ℝ) * Real.log 2 - Real.log (1651 : ℝ)) / Real.log (1650 : ℝ) :=
      (lt_div_iff₀ hlog1650_pos).mpr h1
    linarith
  have hnat : 149 < Nat.primeCounting 1650 := by exact_mod_cast hreal
  omega

private lemma primeCounting_ge_4180 : 336 ≤ Nat.primeCounting 4180 := by
  have hlb := Chebyshev.pi_ge 4180
  have h4181 : ((4180 : ℕ) : ℝ) + 1 = (4181 : ℝ) := by norm_num
  have h4180 : ((4180 : ℕ) : ℝ) = (4180 : ℝ) := by norm_num
  rw [h4181, h4180] at hlb
  have hlog2_lb : (6931 / 10000 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_ub : Real.log 2 < (6932 / 10000 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog4181 : Real.log (4181 : ℝ) ≤ (49 / 4 : ℝ) * Real.log 2 := by
    have h1 : (4181 : ℝ) ^ 4 ≤ (2 : ℝ) ^ 49 := by norm_num
    have h2 := Real.log_le_log (by positivity) h1
    rw [Real.log_pow, Real.log_pow] at h2; norm_num at h2 ⊢; linarith
  have hlog4180 : Real.log (4180 : ℝ) ≤ (49 / 4 : ℝ) * Real.log 2 :=
    le_trans (Real.log_le_log (by norm_num) (by norm_num)) hlog4181
  have hlog4180_pos : 0 < Real.log (4180 : ℝ) := Real.log_pos (by norm_num)
  have hreal : (335 : ℝ) < (Nat.primeCounting 4180 : ℝ) := by
    have h1 : (335 : ℝ) * Real.log (4180 : ℝ) < (4180 : ℝ) * Real.log 2 - Real.log (4181 : ℝ) := by
      nlinarith
    have h2 : (335 : ℝ) < ((4180 : ℝ) * Real.log 2 - Real.log (4181 : ℝ)) / Real.log (4180 : ℝ) :=
      (lt_div_iff₀ hlog4180_pos).mpr h1
    linarith
  have hnat : 335 < Nat.primeCounting 4180 := by exact_mod_cast hreal
  omega

theorem two_mul_primeCounting_le {p x : ℕ} (hp : 11 ≤ p) (hx : 11 ≤ x) :
    2 * Nat.primeCounting x ≤ Nat.primeCounting (p * x) := by
  have hmono : Nat.primeCounting (11 * x) ≤ Nat.primeCounting (p * x) :=
    Nat.monotone_primeCounting (Nat.mul_le_mul_right x hp)
  refine le_trans ?_ hmono
  by_cases h1000 : 1000 ≤ x
  · exact two_mul_primeCounting_le_eleven_large h1000
  · by_cases h380 : 380 ≤ x
    · have h1 : Nat.primeCounting x ≤ Nat.primeCounting 1000 :=
        Nat.monotone_primeCounting (by omega)
      have h2 : Nat.primeCounting 4180 ≤ Nat.primeCounting (11 * x) :=
        Nat.monotone_primeCounting (by omega)
      have := primeCounting_le_1000
      have := primeCounting_ge_4180
      omega
    · by_cases h150 : 150 ≤ x
      · have h1 : Nat.primeCounting x ≤ Nat.primeCounting 379 :=
          Nat.monotone_primeCounting (by omega)
        have h2 : Nat.primeCounting 1650 ≤ Nat.primeCounting (11 * x) :=
          Nat.monotone_primeCounting (by omega)
        have := primeCounting_le_379
        have := primeCounting_ge_1650
        omega
      · by_cases h40 : 40 ≤ x
        · have h1 : Nat.primeCounting x ≤ Nat.primeCounting 149 :=
            Nat.monotone_primeCounting (by omega)
          have h2 : Nat.primeCounting 440 ≤ Nat.primeCounting (11 * x) :=
            Nat.monotone_primeCounting (by omega)
          have := primeCounting_le_149
          have := primeCounting_ge_440
          omega
        · have h1 : Nat.primeCounting x ≤ Nat.primeCounting 39 :=
            Nat.monotone_primeCounting (by omega)
          have h2 : Nat.primeCounting 121 ≤ Nat.primeCounting (11 * x) :=
            Nat.monotone_primeCounting (by omega)
          have := primeCounting_le_39
          have := primeCounting_ge_121
          omega

end JSP000428
