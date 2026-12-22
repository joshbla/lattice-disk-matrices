import LatticeDisk.Sawtooth.CircleExpSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uniform `O(ρ^(2/3))` bound for the circular sawtooth sum

This module establishes the sawtooth estimate from Step 4 of the Uniform Slope Theorem
(`thm:slope` in `paper/main.tex`): there exists an absolute constant `C > 0` such that for
every real `ρ ≥ 1`, `s ∈ [0, 1]`, `u ∈ [0, 1)`, `w ∈ ℝ`, and every interval `J ⊆ [0, ρ - s]`,
`|∑_{x ∈ (u + ℤ) ∩ J} ψ(√(ρ² - (x + s)²) - w)| ≤ C * ρ^(2/3)`.
-/

namespace LatticeDisk.Sawtooth

open Real

/-- The circular phase function `F(x) = √(ρ² - (x + s)²) - w`. -/
noncomputable def F (ρ s w x : ℝ) : ℝ := Real.sqrt (ρ ^ 2 - (x + s) ^ 2) - w

private lemma inv_sqrt_le_two_sub {q : ℕ} (hq : 1 ≤ q) :
    1 / Real.sqrt q ≤ 2 * (Real.sqrt q - Real.sqrt (q - 1 : ℕ)) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hle : Real.sqrt (q - 1 : ℕ) ≤ Real.sqrt q :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le q 1)
  have hsum_pos : 0 < Real.sqrt q + Real.sqrt (q - 1 : ℕ) := by
    linarith [Real.sqrt_nonneg ((q - 1 : ℕ) : ℝ)]
  have hdiff_sq : (Real.sqrt q - Real.sqrt (q - 1 : ℕ)) *
      (Real.sqrt q + Real.sqrt (q - 1 : ℕ)) = 1 := by
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub hq, Nat.cast_one]
    have h1 : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq0.le
    have h2 : Real.sqrt (q - 1 : ℕ) ^ 2 = (q : ℝ) - 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), hcast]
    nlinarith
  have hsub_eq : Real.sqrt q - Real.sqrt (q - 1 : ℕ) =
      1 / (Real.sqrt q + Real.sqrt (q - 1 : ℕ)) := by
    field_simp [hsum_pos.ne']
    linarith
  rw [hsub_eq]
  calc 1 / Real.sqrt q
      = 2 / (2 * Real.sqrt q) := by field_simp
    _ ≤ 2 / (Real.sqrt q + Real.sqrt (q - 1 : ℕ)) :=
        div_le_div_of_nonneg_left (by norm_num) hsum_pos (by linarith)
    _ = 2 * (1 / (Real.sqrt q + Real.sqrt (q - 1 : ℕ))) := by ring

private lemma inv_mul_sqrt_le_two_sub {q : ℕ} (hq : 2 ≤ q) :
    1 / ((q : ℝ) * Real.sqrt q) ≤
      2 * (1 / Real.sqrt (q - 1 : ℕ) - 1 / Real.sqrt q) := by
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hq1 : (0 : ℝ) < (q - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hsq_q : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_p : 0 < Real.sqrt (q - 1 : ℕ) := Real.sqrt_pos.mpr hq1
  have hle : Real.sqrt (q - 1 : ℕ) ≤ Real.sqrt q :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.sub_le q 1)
  have hsum_pos : 0 < Real.sqrt q + Real.sqrt (q - 1 : ℕ) := by linarith
  have hdiff_sq : (Real.sqrt q - Real.sqrt (q - 1 : ℕ)) *
      (Real.sqrt q + Real.sqrt (q - 1 : ℕ)) = 1 := by
    have hcast : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by rw [Nat.cast_sub (by omega), Nat.cast_one]
    have h1 : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt hq0.le
    have h2 : Real.sqrt (q - 1 : ℕ) ^ 2 = (q : ℝ) - 1 := by
      rw [Real.sq_sqrt (Nat.cast_nonneg _), hcast]
    nlinarith
  have hsub : 1 / Real.sqrt (q - 1 : ℕ) - 1 / Real.sqrt q =
      1 / (Real.sqrt (q - 1 : ℕ) * Real.sqrt q * (Real.sqrt q + Real.sqrt (q - 1 : ℕ))) := by
    field_simp [hsq_p.ne', hsq_q.ne', hsum_pos.ne']
    linarith
  rw [hsub]
  have hden_le : Real.sqrt (q - 1 : ℕ) * Real.sqrt q * (Real.sqrt q + Real.sqrt (q - 1 : ℕ)) ≤
      2 * ((q : ℝ) * Real.sqrt q) := by
    have h1 : Real.sqrt (q - 1 : ℕ) * Real.sqrt q ≤ (q : ℝ) := by
      have : Real.sqrt q * Real.sqrt q = (q : ℝ) := Real.mul_self_sqrt hq0.le
      nlinarith
    have h2 : Real.sqrt q + Real.sqrt (q - 1 : ℕ) ≤ 2 * Real.sqrt q := by linarith
    have h10 : 0 ≤ Real.sqrt (q - 1 : ℕ) * Real.sqrt q := by positivity
    nlinarith
  calc 1 / ((q : ℝ) * Real.sqrt q)
      = 2 / (2 * ((q : ℝ) * Real.sqrt q)) := by field_simp
    _ ≤ 2 / (Real.sqrt (q - 1 : ℕ) * Real.sqrt q * (Real.sqrt q + Real.sqrt (q - 1 : ℕ))) :=
        div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_le
    _ = 2 * (1 / (Real.sqrt (q - 1 : ℕ) * Real.sqrt q *
          (Real.sqrt q + Real.sqrt (q - 1 : ℕ)))) := by ring

private lemma sum_Ico_sub_pred (h : ℕ → ℝ) {m n : ℕ} (_hm : 1 ≤ m) (hmn : m ≤ n) :
    ∑ q ∈ Finset.Ico m n, (h q - h (q - 1)) = h (n - 1) - h (m - 1) := by
  induction n, hmn using Nat.le_induction with
  | base =>
    simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih]
    have h1 : k + 1 - 1 = k := by omega
    rw [h1]
    ring

private lemma summable_and_tsum_weight_sqrt {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let a : ℕ → ℝ := fun q =>
      if q = 0 then 0 else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * Real.sqrt q
    Summable a ∧ ∑' q : ℕ, a q ≤ 5 / Real.sqrt δ := by
  intro a
  have ha_nonneg : ∀ q : ℕ, 0 ≤ a q := by
    intro q
    dsimp only [a]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (by positivity) (by positivity)) (Real.sqrt_nonneg _)
  set Q : ℕ := ⌊1 / δ⌋₊
  have hQ1 : 1 ≤ Q := Nat.le_floor (by rw [Nat.cast_one]; exact (one_le_div hδ0).mpr hδ1)
  have hQ_le : (Q : ℝ) ≤ 1 / δ := Nat.floor_le (by positivity)
  have hinv_lt : 1 / δ < (Q : ℝ) + 1 := Nat.lt_floor_add_one (1 / δ)
  have hinv_le_2Q : 1 / δ ≤ 2 * (Q : ℝ) := by
    have : (1 : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hQ1
    linarith
  have hpartial : ∀ N : ℕ, ∑ q ∈ Finset.range N, a q ≤ 5 / Real.sqrt δ := by
    intro N
    have hsplit : ∑ q ∈ Finset.range N, a q ≤
        ∑ q ∈ Finset.range (Q + 1), a q + ∑ q ∈ Finset.Ico (Q + 1) (max N (Q + 1)), a q := by
      rw [Finset.sum_range_add_sum_Ico _ (le_max_right N (Q + 1))]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left N (Q + 1))) (fun q _ _ => ha_nonneg q)
    -- First part: 1 ≤ q ≤ Q
    have hpart1 : ∑ q ∈ Finset.range (Q + 1), a q ≤ 2 / Real.sqrt δ := by
      have h0 : ∑ q ∈ Finset.range (Q + 1), a q = ∑ q ∈ Finset.Ico 1 (Q + 1), a q := by
        have hU : Finset.range (Q + 1) = insert 0 (Finset.Ico 1 (Q + 1)) := by
          ext q; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
        rw [hU, Finset.sum_insert (by simp), show a 0 = 0 by simp [a], zero_add]
      rw [h0]
      have hle1 : ∑ q ∈ Finset.Ico 1 (Q + 1), a q ≤
          ∑ q ∈ Finset.Ico 1 (Q + 1), 2 * (Real.sqrt q - Real.sqrt (q - 1 : ℕ)) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq1 : 1 ≤ q := (Finset.mem_Ico.mp hq).1
        have hq0 : q ≠ 0 := by omega
        have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        dsimp only [a]
        rw [if_neg hq0]
        calc min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * Real.sqrt q
            ≤ (1 / (q : ℝ)) * Real.sqrt q :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)
          _ = 1 / Real.sqrt q := by
              have hsq := Real.mul_self_sqrt hqr.le
              field_simp [(Real.sqrt_pos.mpr hqr).ne']
              linarith
          _ ≤ 2 * (Real.sqrt q - Real.sqrt (q - 1 : ℕ)) := inv_sqrt_le_two_sub hq1
      rw [← Finset.mul_sum, sum_Ico_sub_pred (fun k : ℕ => Real.sqrt k) le_rfl (by omega)] at hle1
      have htel : (Q + 1 - 1 : ℕ) = Q := by omega
      rw [htel, show (1 - 1 : ℕ) = 0 by rfl, Nat.cast_zero, Real.sqrt_zero, sub_zero] at hle1
      have hsqQ : Real.sqrt Q ≤ 1 / Real.sqrt δ := by
        have h1 : Real.sqrt Q ≤ Real.sqrt (1 / δ) := Real.sqrt_le_sqrt hQ_le
        rwa [Real.sqrt_div zero_le_one, Real.sqrt_one] at h1
      have hmul2 : 2 * (1 / Real.sqrt δ) = 2 / Real.sqrt δ := by ring
      linarith
    -- Second part: Q + 1 ≤ q < M
    set M := max N (Q + 1)
    have hpart2 : ∑ q ∈ Finset.Ico (Q + 1) M, a q ≤ 3 / Real.sqrt δ := by
      have hle2 : ∑ q ∈ Finset.Ico (Q + 1) M, a q ≤
          (1 / δ) * ∑ q ∈ Finset.Ico (Q + 1) M,
            2 * (1 / Real.sqrt (q - 1 : ℕ) - 1 / Real.sqrt q) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun q hq => ?_
        have hq2 : 2 ≤ q := by have := (Finset.mem_Ico.mp hq).1; omega
        have hq0 : q ≠ 0 := by omega
        have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
        dsimp only [a]
        rw [if_neg hq0]
        calc min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * Real.sqrt q
            ≤ (1 / (δ * (q : ℝ) ^ 2)) * Real.sqrt q :=
              mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)
          _ = (1 / δ) * (1 / ((q : ℝ) * Real.sqrt q)) := by
              have hsq := Real.mul_self_sqrt hqr.le
              field_simp [hδ0.ne', hqr.ne', (Real.sqrt_pos.mpr hqr).ne']
              nlinarith
          _ ≤ (1 / δ) * (2 * (1 / Real.sqrt (q - 1 : ℕ) - 1 / Real.sqrt q)) :=
              mul_le_mul_of_nonneg_left (inv_mul_sqrt_le_two_sub hq2) (by positivity)
      have htel : ∑ q ∈ Finset.Ico (Q + 1) M,
            2 * (1 / Real.sqrt (q - 1 : ℕ) - 1 / Real.sqrt q) ≤ 2 / Real.sqrt Q := by
        have hrewrite : ∀ q : ℕ,
            2 * (1 / Real.sqrt (q - 1 : ℕ) - 1 / Real.sqrt q) =
              (-2 / Real.sqrt q) - (-2 / Real.sqrt (q - 1 : ℕ)) := by intro q; ring
        simp_rw [hrewrite]
        rw [sum_Ico_sub_pred (fun k : ℕ => -2 / Real.sqrt k) (by omega) (le_max_right N (Q + 1))]
        have h1 : Q + 1 - 1 = Q := by omega
        rw [h1]
        have hnonpos : -2 / Real.sqrt (M - 1 : ℕ) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
        have hneg : -(-2 / Real.sqrt Q) = 2 / Real.sqrt Q := by ring
        linarith
      have hQ_pos : (0 : ℝ) < Q := Nat.cast_pos.mpr (by omega)
      have hbound : (1 / δ) * (2 / Real.sqrt Q) ≤ 3 / Real.sqrt δ := by
        have hinvQ : 1 / Real.sqrt Q ≤ Real.sqrt 2 * Real.sqrt δ := by
          have h1 : 1 / (Q : ℝ) ≤ 2 * δ := by
            rw [div_le_iff₀ hQ_pos]
            have h2 := (div_le_iff₀ hδ0).mp hinv_le_2Q
            linarith
          have h2 : Real.sqrt (1 / (Q : ℝ)) ≤ Real.sqrt (2 * δ) := Real.sqrt_le_sqrt h1
          rw [Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_mul (by norm_num)] at h2
          exact h2
        have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
          rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hstep : (1 / δ) * (2 / Real.sqrt Q) ≤ (1 / δ) * (2 * (Real.sqrt 2 * Real.sqrt δ)) := by
          have : 2 / Real.sqrt Q = 2 * (1 / Real.sqrt Q) := by ring
          rw [this]
          gcongr
        have hsimp : (1 / δ) * (2 * (Real.sqrt 2 * Real.sqrt δ)) = 2 * Real.sqrt 2 / Real.sqrt δ := by
          have hsqδ := Real.mul_self_sqrt hδ0.le
          field_simp [hδ0.ne', (Real.sqrt_pos.mpr hδ0).ne']
          nlinarith
        rw [hsimp] at hstep
        have h3 : 2 * Real.sqrt 2 / Real.sqrt δ ≤ 3 / Real.sqrt δ :=
          div_le_div_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
        linarith
      have h1 : (1 / δ) * ∑ q ∈ Finset.Ico (Q + 1) M,
            2 * (1 / Real.sqrt (q - 1 : ℕ) - 1 / Real.sqrt q) ≤ (1 / δ) * (2 / Real.sqrt Q) :=
        mul_le_mul_of_nonneg_left htel (by positivity)
      linarith
    have hadd5 : 2 / Real.sqrt δ + 3 / Real.sqrt δ = 5 / Real.sqrt δ := by ring
    linarith
  refine ⟨summable_of_sum_range_le ha_nonneg hpartial, ?_⟩
  exact Real.tsum_le_of_sum_range_le ha_nonneg hpartial

private lemma summable_and_tsum_weight_inv_sqrt {δ : ℝ} (hδ0 : 0 < δ) :
    let b : ℕ → ℝ := fun q =>
      if q = 0 then 0 else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * (1 / Real.sqrt q)
    Summable b ∧ ∑' q : ℕ, b q ≤ 3 := by
  intro b
  have hb_nonneg : ∀ q : ℕ, 0 ≤ b q := by
    intro q
    dsimp only [b]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (le_min (by positivity) (by positivity)) (by positivity)
  have hpartial : ∀ N : ℕ, ∑ q ∈ Finset.range N, b q ≤ 3 := by
    intro N
    have hsplit : ∑ q ∈ Finset.range N, b q ≤
        ∑ q ∈ Finset.range 2, b q + ∑ q ∈ Finset.Ico 2 (max N 2), b q := by
      rw [Finset.sum_range_add_sum_Ico _ (le_max_right N 2)]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (le_max_left N 2)) (fun q _ _ => hb_nonneg q)
    have hpart1 : ∑ q ∈ Finset.range 2, b q ≤ 1 := by
      rw [Finset.sum_range_succ, Finset.sum_range_one]
      have hb0 : b 0 = 0 := by simp [b]
      have hb1 : b 1 ≤ 1 := by
        dsimp only [b]
        simp only [one_ne_zero, ↓reduceIte, Nat.cast_one, div_one, Real.sqrt_one, mul_one]
        exact min_le_left _ _
      linarith
    have hpart2 : ∑ q ∈ Finset.Ico 2 (max N 2), b q ≤ 2 := by
      have hle2 : ∑ q ∈ Finset.Ico 2 (max N 2), b q ≤
          ∑ q ∈ Finset.Ico 2 (max N 2),
            ((-2 / Real.sqrt q) - (-2 / Real.sqrt (q - 1 : ℕ))) := by
        refine Finset.sum_le_sum fun q hq => ?_
        have hq2 : 2 ≤ q := (Finset.mem_Ico.mp hq).1
        have hq0 : q ≠ 0 := by omega
        dsimp only [b]
        rw [if_neg hq0]
        calc min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * (1 / Real.sqrt q)
            ≤ (1 / (q : ℝ)) * (1 / Real.sqrt q) :=
              mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
          _ = 1 / ((q : ℝ) * Real.sqrt q) := by ring
          _ ≤ 2 * (1 / Real.sqrt (q - 1 : ℕ) - 1 / Real.sqrt q) := inv_mul_sqrt_le_two_sub hq2
          _ = (-2 / Real.sqrt q) - (-2 / Real.sqrt (q - 1 : ℕ)) := by ring
      rw [sum_Ico_sub_pred (fun k : ℕ => -2 / Real.sqrt k) (by omega) (le_max_right N 2)] at hle2
      have h1 : (2 - 1 : ℕ) = 1 := rfl
      rw [h1, Nat.cast_one, Real.sqrt_one, div_one] at hle2
      have hnonpos : -2 / Real.sqrt ((max N 2) - 1 : ℕ) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.sqrt_nonneg _)
      linarith
    linarith
  refine ⟨summable_of_sum_range_le hb_nonneg hpartial, ?_⟩
  exact Real.tsum_le_of_sum_range_le hb_nonneg hpartial

/-- Core integer-interval sawtooth bound: for `ρ ≥ 1`, `α, w ∈ ℝ`, and any integer interval
`Finset.Icc a b` with `0 ≤ n + α ≤ ρ`, the sawtooth sum is at most `1100 * ρ^(2/3)`. -/
theorem sawtooth_sum_Icc_bound {ρ α w : ℝ} {a b : ℤ}
    (hρ : 1 ≤ ρ)
    (hdom : ∀ n ∈ Finset.Icc a b, 0 ≤ (n : ℝ) + α ∧ (n : ℝ) + α ≤ ρ) :
    |∑ n ∈ Finset.Icc a b, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)| ≤
      1100 * ρ ^ ((2 : ℝ) / 3) := by
  have hρ0 : 0 < ρ := by linarith
  have hrpow_ge_one : (1 : ℝ) ≤ ρ ^ ((2 : ℝ) / 3) := Real.one_le_rpow hρ (by norm_num)
  -- Case 1: ρ < 2 (at most 2 points in Finset.Icc a b)
  by_cases hρ2 : ρ < 2
  · by_cases hab : a ≤ b
    · have ha := hdom a (Finset.left_mem_Icc.mpr hab)
      have hb := hdom b (Finset.right_mem_Icc.mpr hab)
      have hba : (b : ℝ) - (a : ℝ) < 2 := by linarith
      have hba_int : b - a ≤ 1 := by
        have : (b - a : ℤ) < 2 := by exact_mod_cast (show ((b - a : ℤ) : ℝ) < 2 by push_cast; linarith)
        omega
      have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 := by
        have hicc : ((Finset.Icc a b).card : ℤ) = b - a + 1 := by rw [Int.card_Icc]; omega
        have : ((Finset.Icc a b).card : ℤ) ≤ 2 := by omega
        exact_mod_cast this
      calc |∑ n ∈ Finset.Icc a b, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)|
          ≤ ∑ n ∈ Finset.Icc a b, |psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _n ∈ Finset.Icc a b, (1 / 2 : ℝ) := Finset.sum_le_sum fun n _ => abs_psi_le _
        _ = ((Finset.Icc a b).card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 1 := by linarith
        _ ≤ 1100 * ρ ^ ((2 : ℝ) / 3) := by linarith
    · rw [Finset.Icc_eq_empty hab, Finset.sum_empty, abs_zero]
      positivity
  -- Case 2: ρ ≥ 2
  push Not at hρ2
  set Smain : Finset ℤ := (Finset.Icc a b).filter (fun n : ℤ => 2 ≤ ρ - ((n : ℝ) + α))
  set Sedge : Finset ℤ := (Finset.Icc a b).filter (fun n : ℤ => ρ - ((n : ℝ) + α) < 2)
  have hdisj : Disjoint Smain Sedge := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Smain, Sedge, Finset.mem_filter] at h1 h2
    linarith
  have hunion : Finset.Icc a b = Smain ∪ Sedge := by
    ext n
    simp only [Finset.mem_union, Smain, Sedge, Finset.mem_filter]
    constructor
    · intro hn
      by_cases h : 2 ≤ ρ - ((n : ℝ) + α)
      · exact Or.inl ⟨hn, h⟩
      · exact Or.inr ⟨hn, lt_of_not_ge h⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  -- Bound on Sedge: at most 2 points, so sum has abs ≤ 1
  have hedge_bound : |∑ n ∈ Sedge, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)| ≤ 1 := by
    have hcard : (Sedge.card : ℝ) ≤ 2 := by
      by_cases hne : Sedge.Nonempty
      · set n1 := Sedge.min' hne
        set n2 := Sedge.max' hne
        have hn1 := Finset.min'_mem Sedge hne
        have hn2 := Finset.max'_mem Sedge hne
        have hsub : Sedge ⊆ Finset.Icc n1 n2 := fun x hx =>
          Finset.mem_Icc.mpr ⟨Finset.min'_le Sedge x hx, Finset.le_max' Sedge x hx⟩
        have hn1_le : n1 ≤ n2 := Finset.min'_le Sedge n2 hn2
        have hlt1 : ρ - ((n1 : ℝ) + α) < 2 := (Finset.mem_filter.mp hn1).2
        have hle2 : (n2 : ℝ) + α ≤ ρ := (hdom n2 (Finset.mem_filter.mp hn2).1).2
        have hdiff_lt : ((n2 - n1 : ℤ) : ℝ) < 2 := by push_cast; linarith
        have hdiff_int : n2 - n1 ≤ 1 := by
          have : n2 - n1 < 2 := by exact_mod_cast hdiff_lt
          omega
        have hc : Sedge.card ≤ (Finset.Icc n1 n2).card := Finset.card_le_card hsub
        have hicc : ((Finset.Icc n1 n2).card : ℤ) = n2 - n1 + 1 := by rw [Int.card_Icc]; omega
        have hc' : (Sedge.card : ℤ) ≤ 2 := by
          have : (Sedge.card : ℤ) ≤ ((Finset.Icc n1 n2).card : ℤ) := by exact_mod_cast hc
          omega
        exact_mod_cast hc'
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
        norm_num
    calc |∑ n ∈ Sedge, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)|
        ≤ ∑ n ∈ Sedge, |psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Sedge, (1 / 2 : ℝ) := Finset.sum_le_sum fun n _ => abs_psi_le _
      _ = (Sedge.card : ℝ) * (1 / 2) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 := by linarith
  -- Bound on Smain using smoothing + exponential sum bound
  set r : ℝ := ρ ^ ((1 : ℝ) / 3)
  have hr_ge_one : 1 ≤ r := Real.one_le_rpow hρ (by norm_num)
  have hr_pos : 0 < r := by linarith
  have hr_cube : r ^ 3 = ρ := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  have hr_sq : r ^ 2 = ρ ^ ((2 : ℝ) / 3) := by
    dsimp only [r]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hρ0.le]
    norm_num
  set δ : ℝ := 1 / r
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := (div_le_one hr_pos).mpr hr_ge_one
  have hsqrt_ρ_div_δ : Real.sqrt ρ / Real.sqrt δ = r ^ 2 := by
    have hlhs0 : 0 ≤ Real.sqrt ρ / Real.sqrt δ := by positivity
    have hsq : (Real.sqrt ρ / Real.sqrt δ) ^ 2 = (r ^ 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hρ0.le, Real.sq_sqrt hδ0.le]
      dsimp only [δ]
      rw [one_div, div_inv_eq_mul, ← hr_cube]
      ring
    exact (sq_eq_sq₀ hlhs0 (sq_nonneg r)).mp hsq
  have hsqrt_ρ_le : Real.sqrt ρ ≤ r ^ 2 := by
    have h1 : ρ ≤ (r ^ 2) ^ 2 := by
      rw [← hr_cube]
      have : r ^ 3 ≤ r ^ 4 := by
        have hr3 : 0 ≤ r ^ 3 := by positivity
        nlinarith [show r ^ 4 = r ^ 3 * r by ring]
      linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring]
    rw [← Real.sqrt_sq (sq_nonneg r)]
    exact Real.sqrt_le_sqrt h1
  have hmain_bound : |∑ n ∈ Smain, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)| ≤
      1079 * r ^ 2 := by
    by_cases hne : Smain.Nonempty
    · have hconv : ∀ x ∈ Smain, ∀ y ∈ Smain, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ Smain := by
        intro x hx y hy z hxz hzy
        simp only [Smain, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
        have hzy' : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hzy
        exact ⟨⟨by omega, by omega⟩, by linarith [hy.2]⟩
      set a' := Smain.min' hne
      set b' := Smain.max' hne
      have hSmain_eq : Smain = Finset.Icc a' b' := finset_eq_Icc_of_convex hne hconv
      have hmain_dom : ∀ n ∈ Finset.Icc a' b', 0 ≤ (n : ℝ) + α ∧ 2 ≤ ρ - ((n : ℝ) + α) := by
        intro n hn
        rw [← hSmain_eq] at hn
        simp only [Smain, Finset.mem_filter] at hn
        exact ⟨(hdom n hn.1).1, hn.2⟩
      have hcard_main : (Smain.card : ℝ) ≤ 2 * ρ := by
        rw [hSmain_eq]
        have hab' : a' ≤ b' := Finset.min'_le Smain b' (Finset.max'_mem Smain hne)
        have ha' := hmain_dom a' (Finset.left_mem_Icc.mpr hab')
        have hb' := hmain_dom b' (Finset.right_mem_Icc.mpr hab')
        have hicc : ((Finset.Icc a' b').card : ℤ) = b' - a' + 1 := by rw [Int.card_Icc]; omega
        have hcast : ((Finset.Icc a' b').card : ℝ) = (b' : ℝ) - (a' : ℝ) + 1 := by
          exact_mod_cast hicc
        linarith
      set M : ℕ → ℝ := fun q =>
        176 * Real.sqrt q * Real.sqrt ρ + 66 * (1 / Real.sqrt q) * Real.sqrt ρ
      have hM : ∀ q : ℕ, 1 ≤ q →
          ‖∑ n ∈ Smain, e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ ≤ M q := by
        intro q hq
        rw [hSmain_eq]
        exact circle_exp_sum_full hρ2 hq hmain_dom
      obtain ⟨hsum_a, htsum_a⟩ := summable_and_tsum_weight_sqrt hδ0 hδ1
      obtain ⟨hsum_b, htsum_b⟩ := summable_and_tsum_weight_inv_sqrt hδ0
      have hfun_eq : (fun q : ℕ =>
            if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q) =
          fun q : ℕ =>
            (176 * Real.sqrt ρ) *
              (if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * Real.sqrt q) +
            (66 * Real.sqrt ρ) *
              (if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * (1 / Real.sqrt q)) := by
        ext q
        by_cases hq : q = 0
        · simp [hq]
        · simp only [if_neg hq, M]
          ring
      have hM_sum : Summable (fun q : ℕ =>
          if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q) := by
        rw [hfun_eq]
        exact (hsum_a.mul_left _).add (hsum_b.mul_left _)
      have hsmooth := abs_sum_psi_le_of_exp_bound Smain
        (fun n => Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w) hδ0 hδ1 hM hM_sum
      have htsum_bound :
          ∑' q : ℕ, (if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q) ≤
            1078 * r ^ 2 := by
        rw [hfun_eq, (hsum_a.mul_left _).tsum_add (hsum_b.mul_left _),
          tsum_mul_left, tsum_mul_left]
        have h1 : 176 * Real.sqrt ρ *
            ∑' q : ℕ, (if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * Real.sqrt q) ≤
            176 * Real.sqrt ρ * (5 / Real.sqrt δ) :=
          mul_le_mul_of_nonneg_left htsum_a (by positivity)
        have h2 : 66 * Real.sqrt ρ *
            ∑' q : ℕ, (if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * (1 / Real.sqrt q)) ≤
            66 * Real.sqrt ρ * 3 :=
          mul_le_mul_of_nonneg_left htsum_b (by positivity)
        have h1' : 176 * Real.sqrt ρ * (5 / Real.sqrt δ) = 880 * r ^ 2 := by
          calc 176 * Real.sqrt ρ * (5 / Real.sqrt δ)
              = 880 * (Real.sqrt ρ / Real.sqrt δ) := by ring
            _ = 880 * r ^ 2 := by rw [hsqrt_ρ_div_δ]
        linarith
      have hcard_δ : (Smain.card : ℝ) * (δ / 2) ≤ r ^ 2 := by
        calc (Smain.card : ℝ) * (δ / 2)
            ≤ (2 * ρ) * (δ / 2) := mul_le_mul_of_nonneg_right hcard_main (by positivity)
          _ = ρ / r := by dsimp only [δ]; ring
          _ = r ^ 2 := by
              rw [← hr_cube]
              field_simp [hr_pos.ne']
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
      positivity
  -- Combine Smain and Sedge
  rw [hunion, Finset.sum_union hdisj]
  calc |∑ n ∈ Smain, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w) +
          ∑ n ∈ Sedge, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)|
      ≤ |∑ n ∈ Smain, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)| +
          |∑ n ∈ Sedge, psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)| := abs_add_le _ _
    _ ≤ 1079 * r ^ 2 + 1 := by linarith
    _ ≤ 1100 * r ^ 2 := by nlinarith [hr_ge_one]
    _ = 1100 * ρ ^ ((2 : ℝ) / 3) := by rw [hr_sq]

/-- Finiteness of `(u + ℤ) ∩ J` whenever `J ⊆ [0, ρ - s]`. -/
lemma shiftedInt_inter_finite {ρ s u : ℝ} {J : Set ℝ} (hJ : J ⊆ Set.Icc 0 (ρ - s)) :
    (Set.range (fun n : ℤ => u + (n : ℝ)) ∩ J).Finite := by
  have hsub : Set.range (fun n : ℤ => u + (n : ℝ)) ∩ J ⊆
      (fun n : ℤ => u + (n : ℝ)) '' ↑(Finset.Icc ⌈-u⌉ ⌊ρ - s - u⌋) := by
    rintro x ⟨⟨n, rfl⟩, hxJ⟩
    obtain ⟨h0, h1⟩ := hJ hxJ
    refine ⟨n, ?_, rfl⟩
    simp only [Finset.mem_coe, Finset.mem_Icc]
    exact ⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩
  exact ((Finset.Icc ⌈-u⌉ ⌊ρ - s - u⌋).finite_toSet.image _).subset hsub

/-- Step 4 of the Uniform Slope Theorem (`thm:slope` in `paper/main.tex`), stated with an
explicit `Finset.sum` over `(u + ℤ) ∩ J`. -/
theorem sawtooth_sum_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ s u w : ℝ), 1 ≤ ρ → s ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Ico (0 : ℝ) 1 →
        ∀ (J : Set ℝ), J.OrdConnected → J ⊆ Set.Icc 0 (ρ - s) →
          ∀ (hfin : (Set.range (fun n : ℤ => u + (n : ℝ)) ∩ J).Finite),
            |∑ x ∈ hfin.toFinset, psi (F ρ s w x)| ≤ C * ρ ^ ((2 : ℝ) / 3) := by
  refine ⟨1100, by norm_num, ?_⟩
  intro ρ s u w hρ hs _hu J hJ_ord hJ_sub hfin
  classical
  set T : Finset ℤ := (Finset.Icc ⌈-u⌉ ⌊ρ - s - u⌋).filter (fun n => u + (n : ℝ) ∈ J)
  have himg : hfin.toFinset = T.image (fun n : ℤ => u + (n : ℝ)) := by
    ext x
    simp only [Set.Finite.mem_toFinset, Set.mem_inter_iff, Set.mem_range, Finset.mem_image,
      T, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨n, rfl⟩, hxJ⟩
      obtain ⟨h0, h1⟩ := hJ_sub hxJ
      exact ⟨n, ⟨⟨Int.ceil_le.mpr (by linarith), Int.le_floor.mpr (by linarith)⟩, hxJ⟩, rfl⟩
    · rintro ⟨n, ⟨_, hnJ⟩, rfl⟩
      exact ⟨⟨n, rfl⟩, hnJ⟩
  have hinj : Set.InjOn (fun n : ℤ => u + (n : ℝ)) ↑T := by
    intro n₁ _ n₂ _ heq
    have : (n₁ : ℝ) = (n₂ : ℝ) := by linarith
    exact_mod_cast this
  rw [himg, Finset.sum_image hinj]
  by_cases hne : T.Nonempty
  · have hconv : ∀ x ∈ T, ∀ y ∈ T, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ T := by
      intro x hx y hy z hxz hzy
      simp only [T, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
      have hzJ : u + (z : ℝ) ∈ J :=
        hJ_ord.out hx.2 hy.2 ⟨by linarith [show (x : ℝ) ≤ (z : ℝ) by exact_mod_cast hxz],
          by linarith [show (z : ℝ) ≤ (y : ℝ) by exact_mod_cast hzy]⟩
      exact ⟨⟨by omega, by omega⟩, hzJ⟩
    rw [finset_eq_Icc_of_convex hne hconv]
    have hdom : ∀ n ∈ Finset.Icc (T.min' hne) (T.max' hne),
        0 ≤ (n : ℝ) + (u + s) ∧ (n : ℝ) + (u + s) ≤ ρ := by
      intro n hn
      rw [← finset_eq_Icc_of_convex hne hconv] at hn
      have hnJ : u + (n : ℝ) ∈ J := (Finset.mem_filter.mp hn).2
      obtain ⟨h0, h1⟩ := hJ_sub hnJ
      exact ⟨by linarith [hs.1], by linarith⟩
    have hrew : ∑ n ∈ Finset.Icc (T.min' hne) (T.max' hne), psi (F ρ s w (u + (n : ℝ))) =
        ∑ n ∈ Finset.Icc (T.min' hne) (T.max' hne),
          psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + (u + s)) ^ 2) - w) := by
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold F
      congr 4
      ring
    rw [hrew]
    exact sawtooth_sum_Icc_bound hρ hdom
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
    have hρ0 : 0 < ρ := by linarith
    positivity

/-- Equivalent statement of Step 4 using `finsum` (`∑ᶠ`), requiring no finiteness proof argument. -/
theorem sawtooth_finsum_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ s u w : ℝ), 1 ≤ ρ → s ∈ Set.Icc (0 : ℝ) 1 → u ∈ Set.Ico (0 : ℝ) 1 →
        ∀ (J : Set ℝ), J.OrdConnected → J ⊆ Set.Icc 0 (ρ - s) →
          |∑ᶠ x ∈ Set.range (fun n : ℤ => u + (n : ℝ)) ∩ J, psi (F ρ s w x)| ≤
            C * ρ ^ ((2 : ℝ) / 3) := by
  obtain ⟨C, hC, hbound⟩ := sawtooth_sum_bound
  refine ⟨C, hC, ?_⟩
  intro ρ s u w hρ hs hu J hJ_ord hJ_sub
  have hfin := shiftedInt_inter_finite (u := u) hJ_sub
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin]
  exact hbound ρ s u w hρ hs hu J hJ_ord hJ_sub hfin

end LatticeDisk.Sawtooth
