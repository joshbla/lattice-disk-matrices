import LatticeDisk.Maximisers.Deficit

/-!
# Diagonal double-drop bound (`lem:diag-drop`) and outer bounds (`thm:max-outer`)

Proves Lemma `lem:diag-drop` and Theorem `thm:max-outer` of `paper/main.tex`:
- `diag_drop_bound`: for `R ≥ 12`, `(a, b) ∈ 𝓜_R`, and `n ∈ {m, m - 1}`,
  `W < max(65, 8 √D + 17) / (4 n)` where `D = 8R² - n²`.
- `max_outer_a`: `|u| + |v| < 3 / √R`, `‖(a, b) - (1/4, 1/4)‖₂ < 3 / √R`, and
  `diam(𝓜_R) < 6 / √R`.
- `max_outer_b`: `W_+ < 3 min(R^(-1/2), 1 - θ_R)` (with `W_+ < (Δ_+ + 5) / (4(m + 1))` for `R ≥ 2`)
  and `W_- < 8 √(θ_R / R)` (with `W_- < 9 √Δ_- / m` for `R ≥ 12`).
- `max_outer_c`: `area(𝓜_R) ≤ 48 √(θ_R / R) min(R^(-1/2), 1 - θ_R)`.
-/

namespace LatticeDisk.Maximisers

open LatticeDisk MeasureTheory

/-! ### Helper arithmetic for `R ≥ 12` -/

private lemma m_eq_33_at_12 : m 12 = 33 := by
  unfold m
  apply le_antisymm
  · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
    have hsq : (Real.sqrt 8 * (12 : ℝ)) ^ 2 < (34 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast; nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (by norm_num : (0 : ℝ) ≤ 12)]
  · apply Nat.le_floor
    have hsq : (33 : ℝ) ^ 2 ≤ (Real.sqrt 8 * (12 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast; nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (by norm_num : (0 : ℝ) ≤ 12)]

private lemma m_eq_36_at_13 : m 13 = 36 := by
  unfold m
  apply le_antisymm
  · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
    have hsq : (Real.sqrt 8 * (13 : ℝ)) ^ 2 < (37 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast; nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (by norm_num : (0 : ℝ) ≤ 13)]
  · apply Nat.le_floor
    have hsq : (36 : ℝ) ^ 2 ≤ (Real.sqrt 8 * (13 : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast; nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (by norm_num : (0 : ℝ) ≤ 13)]

private lemma sqrt_eight_bounds : (2828 / 1000 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < (2829 / 1000 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2828 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2829 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_two_bounds : (1414 / 1000 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < (1415 / 1000 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1415 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- Pick `d ∈ {t, t+1, t+2, t+3}` with `d % 2 = n % 2` and `(-1)^((n - 2 - d)/2) * w = -|w|`. -/
private lemma exists_parity_sign_d (n t : ℕ) (ht : t + 5 ≤ n) (w : ℝ) :
    ∃ d : ℕ, t ≤ d ∧ d ≤ t + 3 ∧ d % 2 = n % 2 ∧
      (-1 : ℝ) ^ ((n - 2 - d) / 2) * w = -|w| := by
  set d₀ : ℕ := if t % 2 = n % 2 then t else t + 1
  have hd₀_ge : t ≤ d₀ := by dsimp only [d₀]; split_ifs <;> omega
  have hd₀_le : d₀ + 2 ≤ t + 3 := by dsimp only [d₀]; split_ifs <;> omega
  have hd₀_mod : d₀ % 2 = n % 2 := by dsimp only [d₀]; split_ifs <;> omega
  have hd₁_mod : (d₀ + 2) % 2 = n % 2 := by omega
  have hi_step : (n - 2 - d₀) / 2 = (n - 2 - (d₀ + 2)) / 2 + 1 := by omega
  have hflip : (-1 : ℝ) ^ ((n - 2 - d₀) / 2) = -((-1 : ℝ) ^ ((n - 2 - (d₀ + 2)) / 2)) := by
    rw [hi_step, pow_succ]; ring
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw]
    rcases Nat.even_or_odd ((n - 2 - d₀) / 2) with hev | hodd
    · refine ⟨d₀ + 2, by omega, hd₀_le, hd₁_mod, ?_⟩
      have h1 : (-1 : ℝ) ^ ((n - 2 - d₀) / 2) = 1 := hev.neg_one_pow
      have h2 : (-1 : ℝ) ^ ((n - 2 - (d₀ + 2)) / 2) = -1 := by linarith
      rw [h2]; ring
    · refine ⟨d₀, hd₀_ge, by omega, hd₀_mod, ?_⟩
      rw [hodd.neg_one_pow]; ring
  · rw [abs_of_neg hw]
    rcases Nat.even_or_odd ((n - 2 - d₀) / 2) with hev | hodd
    · refine ⟨d₀, hd₀_ge, by omega, hd₀_mod, ?_⟩
      rw [hev.neg_one_pow]; ring
    · refine ⟨d₀ + 2, by omega, hd₀_le, hd₁_mod, ?_⟩
      have h1 : (-1 : ℝ) ^ ((n - 2 - d₀) / 2) = -1 := hodd.neg_one_pow
      have h2 : (-1 : ℝ) ^ ((n - 2 - (d₀ + 2)) / 2) = 1 := by linarith
      rw [h2]; ring

/-! ### `lem:diag-drop`: Unified diagonal double-drop bound -/

set_option maxHeartbeats 800000 in
/-- `lem:diag-drop`: for `R ≥ 12`, `(a, b) ∈ 𝓜_R`, and `n ∈ {m, m - 1}`,
putting `D = 8R² - n²` and `W = W_-` (if `n = m`) or `W = W_+` (if `n = m - 1`),
we have `W < max(65, 8 √D + 17) / (4 n)`. -/
theorem diag_drop_bound {R n : ℕ} (hR : 12 ≤ R) {a b : ℝ} (hmem : (a, b) ∈ maxSet R)
    (hn : n = m R ∨ n = m R - 1) :
    (if n = m R then WMinus R a b else WPlus R a b) <
      max 65 (8 * Real.sqrt ((8 * R ^ 2 - n ^ 2 : ℕ) : ℝ) + 17) / (4 * (n : ℝ)) := by
  have hR1 : 1 ≤ R := by omega
  have hR2 : 2 ≤ R := by omega
  have hab : (a, b) ∈ Omega := hmem.1
  have hR_real : (12 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hsq8 := sqrt_eight_bounds
  have hm_le : (m R : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := m_le_sqrt_eight_mul R
  have hm_gt : Real.sqrt 8 * (R : ℝ) - 1 < (m R : ℝ) := by
    linarith [sqrt_eight_mul_lt_m_add_one R]
  have hm_ge_33 : 33 ≤ m R := by
    have : (32.9 : ℝ) < (m R : ℝ) := by nlinarith
    have : (32 : ℝ) < (m R : ℝ) := by linarith
    have : 32 < m R := by exact_mod_cast this
    omega
  have hn_le_m : n ≤ m R := by rcases hn with rfl | rfl <;> omega
  have hn_ge_32 : 32 ≤ n := by rcases hn with rfl | rfl <;> omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm_sq_lt : (m R) ^ 2 < 8 * R ^ 2 := m_sq_lt R hR1
  have hn_sq_lt : n ^ 2 < 8 * R ^ 2 := lt_of_le_of_lt (Nat.pow_le_pow_left hn_le_m 2) hm_sq_lt
  set D : ℕ := 8 * R ^ 2 - n ^ 2
  have hD_cast : (D : ℝ) = 8 * (R : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
    rw [Nat.cast_sub hn_sq_lt.le]; push_cast; rfl
  have hD_ge4 : 4 ≤ D := by
    have h4 := four_le_deltaMinus hR1
    unfold deltaMinus at h4
    have : n ^ 2 ≤ (m R) ^ 2 := Nat.pow_le_pow_left hn_le_m 2
    omega
  have hD_pos : (0 : ℝ) < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  -- Key geometric bound: `max(6, √D + 2) < 4R - 2 - n` and `4R - 2 - n < n - 2`
  have h4R_gt_n : 4 * R - 2 - n < n - 2 := by
    have h1 : (2 * R : ℝ) < (n : ℝ) := by
      have hn_real : (m R : ℝ) - 1 ≤ (n : ℝ) := by
        rcases hn with rfl | rfl
        · linarith
        · rw [Nat.cast_sub (by omega)]; simp
      nlinarith
    have h2 : 2 * R < n := by exact_mod_cast h1
    omega
  have h6_lt_room : 6 < 4 * R - 2 - n := by
    have h1 : (n : ℝ) + 9 < 4 * (R : ℝ) := by
      have : (n : ℝ) ≤ (m R : ℝ) := by exact_mod_cast hn_le_m
      nlinarith
    have h2 : n + 9 < 4 * R := by exact_mod_cast h1
    omega
  have hsqrtD_lt_room : Real.sqrt (D : ℝ) + 2 < ((4 * R - 2 - n : ℕ) : ℝ) := by
    have hroom_cast : ((4 * R - 2 - n : ℕ) : ℝ) = 4 * (R : ℝ) - 2 - (n : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; rfl
    rw [hroom_cast]
    have hpos_rhs : 0 < 4 * (R : ℝ) - 4 - (n : ℝ) := by
      have : (n : ℝ) ≤ (m R : ℝ) := by exact_mod_cast hn_le_m
      nlinarith
    suffices hsq : (D : ℝ) < (4 * (R : ℝ) - 4 - (n : ℝ)) ^ 2 by
      have h1 : Real.sqrt (D : ℝ) < 4 * (R : ℝ) - 4 - (n : ℝ) := by
        rw [← Real.sqrt_sq hpos_rhs.le]
        exact Real.sqrt_lt_sqrt hD_pos.le hsq
      linarith
    rw [hD_cast]
    rcases hn with rfl | rfl
    · have hD_ub : 8 * (R : ℝ) ^ 2 - (m R : ℝ) ^ 2 < 566 / 100 * (R : ℝ) := by
        have hsq8_eq : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have h0 : 0 ≤ Real.sqrt 8 * (R : ℝ) - 1 := by nlinarith only [hsq8.1, hR_real]
        nlinarith only [hm_gt, h0, hsq8_eq, hsq8.2, hR_real]
      have hlin : 117 / 100 * (R : ℝ) - 4 < 4 * (R : ℝ) - 4 - (m R : ℝ) := by
        nlinarith only [hm_le, hsq8.2, hR_real]
      have hlin_pos : 0 < 117 / 100 * (R : ℝ) - 4 := by linarith only [hR_real]
      nlinarith only [hD_ub, hlin, hlin_pos, hR_real]
    · by_cases hR12 : R = 12
      · subst hR12; rw [m_eq_33_at_12]; norm_num
      · by_cases hR13 : R = 13
        · subst hR13; rw [m_eq_36_at_13]; norm_num
        · have hR14 : (14 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 14 ≤ R by omega)
          have hm1_cast : ((m R - 1 : ℕ) : ℝ) = (m R : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          rw [hm1_cast]
          have hD_ub : 8 * (R : ℝ) ^ 2 - ((m R : ℝ) - 1) ^ 2 < 1132 / 100 * (R : ℝ) - 4 := by
            have hsq8_eq : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
            have h0 : 0 ≤ Real.sqrt 8 * (R : ℝ) - 2 := by nlinarith only [hsq8.1, hR14]
            nlinarith only [hm_gt, h0, hsq8_eq, hsq8.2, hR14]
          have hlin : 117 / 100 * (R : ℝ) - 3 < 4 * (R : ℝ) - 4 - ((m R : ℝ) - 1) := by
            nlinarith only [hm_le, hsq8.2, hR14]
          have hlin_pos : 0 < 117 / 100 * (R : ℝ) - 3 := by linarith only [hR14]
          nlinarith only [hD_ub, hlin, hlin_pos, hR14]
  -- Proceed by contradiction
  set w : ℝ := if n = m R then wMinus R a b else wPlus R a b
  set tw : ℝ := if n = m R then wPlus R a b else wMinus R a b
  set W : ℝ := if n = m R then WMinus R a b else WPlus R a b
  have hW_eq : W = |w| := by dsimp only [W, w]; split_ifs <;> rfl
  have hW_le : W ≤ 1 / 2 := by
    dsimp only [W]; split_ifs
    · exact WMinus_le_half hab
    · exact WPlus_le_half hab
  have htw_le : |tw| ≤ 1 / 2 := by
    dsimp only [tw]; split_ifs
    · exact WPlus_le_half hab
    · exact WMinus_le_half hab
  by_contra! hge
  have h4nW : max 65 (8 * Real.sqrt (D : ℝ) + 17) ≤ 4 * (n : ℝ) * W := by
    have h1 := (div_le_iff₀ (by positivity : (0 : ℝ) < 4 * (n : ℝ))).1 hge
    linarith
  have hW_pos : 0 < W := by
    have h65 : (65 : ℝ) ≤ 4 * (n : ℝ) * W := le_trans (le_max_left _ _) h4nW
    nlinarith only [h65, hn_pos]
  -- Choose `d` according to whether `√D ≥ 5` or `√D < 5`
  have hd_exists : ∃ d : ℕ, 3 ≤ d ∧ (d : ℝ) ≤ max 6 (Real.sqrt (D : ℝ) + 2) ∧
      d % 2 = n % 2 ∧ (-1 : ℝ) ^ ((n - 2 - d) / 2) * w = -W ∧
      ((d : ℝ) + 2) ^ 2 + 1 - (D : ℝ) ≤ 4 * (n : ℝ) * W ∧
      (D : ℝ) - ((d : ℝ) - 2) ^ 2 < 4 * (n : ℝ) * W := by
    by_cases hD5 : 5 ≤ Real.sqrt (D : ℝ)
    · set t : ℕ := ⌊Real.sqrt (D : ℝ) - 2⌋₊ + 1
      have ht_gt : Real.sqrt (D : ℝ) - 2 < (t : ℝ) := by
        dsimp only [t]; push_cast; exact Nat.lt_floor_add_one _
      have ht_le : (t : ℝ) ≤ Real.sqrt (D : ℝ) - 1 := by
        dsimp only [t]; push_cast
        linarith [Nat.floor_le (by linarith : (0 : ℝ) ≤ Real.sqrt (D : ℝ) - 2)]
      have ht_ge4 : 4 ≤ t := by
        have : (3 : ℝ) < (t : ℝ) := by linarith
        have : 3 < t := by exact_mod_cast this
        omega
      have ht5_le : t + 5 ≤ n := by
        have h1 : (t : ℝ) + 3 ≤ Real.sqrt (D : ℝ) + 2 := by linarith
        have h2 : (t : ℝ) + 3 < ((4 * R - 2 - n : ℕ) : ℝ) := lt_of_le_of_lt h1 hsqrtD_lt_room
        have h3 : t + 3 < 4 * R - 2 - n := by exact_mod_cast h2
        omega
      obtain ⟨d, hd_lo, hd_hi, hd_mod, hd_sign⟩ := exists_parity_sign_d n t ht5_le w
      have hd_gt : Real.sqrt (D : ℝ) - 2 < (d : ℝ) := by
        have : (t : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
        linarith
      have hd_ub : (d : ℝ) ≤ Real.sqrt (D : ℝ) + 2 := by
        have : (d : ℝ) ≤ (t : ℝ) + 3 := by exact_mod_cast hd_hi
        linarith
      have hsqD : Real.sqrt (D : ℝ) ^ 2 = (D : ℝ) := Real.sq_sqrt hD_pos.le
      have h8D : 8 * Real.sqrt (D : ℝ) + 17 ≤ 4 * (n : ℝ) * W :=
        le_trans (le_max_right _ _) h4nW
      refine ⟨d, by omega, le_trans hd_ub (le_max_right _ _), hd_mod, by rw [← hW_eq] at hd_sign; exact hd_sign, ?_, ?_⟩
      · nlinarith
      · nlinarith
    · push_neg at hD5
      have ht5_le : 3 + 5 ≤ n := by omega
      obtain ⟨d, hd_lo, hd_hi, hd_mod, hd_sign⟩ := exists_parity_sign_d n 3 ht5_le w
      have hd_cast_ge : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_lo
      have hd_cast_le : (d : ℝ) ≤ 6 := by exact_mod_cast hd_hi
      have hD_lt25 : (D : ℝ) < 25 := by
        have h1 : Real.sqrt (D : ℝ) ^ 2 < 5 ^ 2 := by nlinarith [Real.sqrt_nonneg (D : ℝ)]
        rw [Real.sq_sqrt hD_pos.le] at h1
        linarith
      have hD_ge4' : (4 : ℝ) ≤ (D : ℝ) := by exact_mod_cast hD_ge4
      have h65 : (65 : ℝ) ≤ 4 * (n : ℝ) * W := le_trans (le_max_left _ _) h4nW
      refine ⟨d, hd_lo, le_trans hd_cast_le (le_max_left _ _), hd_mod, by rw [← hW_eq] at hd_sign; exact hd_sign, ?_, ?_⟩
      · nlinarith
      · nlinarith
  obtain ⟨d, hd3, hd_max, hd_mod, hd_sign, hnum1, hnum2⟩ := hd_exists
  have hd_lt_room : d < 4 * R - 2 - n := by
    have h1 : (d : ℝ) < ((4 * R - 2 - n : ℕ) : ℝ) := by
      refine lt_of_le_of_lt hd_max (max_lt ?_ hsqrtD_lt_room)
      exact_mod_cast h6_lt_room
    exact_mod_cast h1
  set i : ℕ := (n - 2 - d) / 2
  set j : ℕ := (n - 2 + d) / 2
  have h2i : 2 * i = n - 2 - d := by omega
  have h2j : 2 * j = n - 2 + d := by omega
  have hij1 : i + (j + 1) = n - 1 := by omega
  have hi1j : (i + 1) + j = n - 1 := by omega
  have hj1_lt : j + 1 < 2 * R := by omega
  have hj_lt : j < 2 * R := by omega
  have hi_lt : i < 2 * R := by omega
  have hi1_lt : i + 1 < 2 * R := by omega
  -- Sign combinations for `(i, j + 1)` and `(i + 1, j)`
  have hsign1 :
      (-1 : ℝ) ^ i * (a - 1 / 4) + (-1 : ℝ) ^ (j + 1) * (b - 1 / 4) = -W ∧
      (-1 : ℝ) ^ i * (a - 1 / 4) - (-1 : ℝ) ^ (j + 1) * (b - 1 / 4) = (-1 : ℝ) ^ i * tw := by
    rcases hn with rfl | rfl
    · have hpar : Even (i + (j + 1)) ↔ ¬ Even (m R) := by
        rw [hij1]; rcases Nat.even_or_odd (m R) with ⟨l, hl⟩ | ⟨l, hl⟩
        · constructor
          · rintro ⟨q, hq⟩ _; omega
          · intro h; exact absurd ⟨l, hl⟩ h
        · constructor
          · intro _ ⟨q, hq⟩; omega
          · intro _; exact ⟨l, by omega⟩
      have hs := sign_combo_opp_parity R a b hpar
      simp only [w, tw, ↓reduceIte] at hd_sign ⊢
      exact ⟨by rw [hs.1, hd_sign], hs.2⟩
    · have hne : m R - 1 ≠ m R := by omega
      have hpar : Even (i + (j + 1)) ↔ Even (m R) := by
        rw [hij1]; rcases Nat.even_or_odd (m R) with ⟨l, hl⟩ | ⟨l, hl⟩
        · exact ⟨fun _ => ⟨l, hl⟩, fun _ => ⟨l - 1, by omega⟩⟩
        · exact ⟨fun ⟨q, hq⟩ => by exfalso; omega, fun ⟨q, hq⟩ => by exfalso; omega⟩
      have hs := sign_combo_same_parity R a b hpar
      simp only [w, tw, hne, ↓reduceIte] at hd_sign ⊢
      exact ⟨by rw [hs.1, hd_sign], hs.2⟩
  have hsign2 :
      (-1 : ℝ) ^ (i + 1) * (a - 1 / 4) + (-1 : ℝ) ^ j * (b - 1 / 4) = W ∧
      (-1 : ℝ) ^ (i + 1) * (a - 1 / 4) - (-1 : ℝ) ^ j * (b - 1 / 4) = -((-1 : ℝ) ^ i * tw) := by
    have hpi : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by rw [pow_succ]; ring
    have hpj : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
    rw [hpj] at hsign1
    constructor <;> rw [hpi] <;> linarith [hsign1.1, hsign1.2]
  -- Evaluate `diag_quad` at `(i, j + 1)` and `(i + 1, j)`
  have hin : (sortedDist a i) ^ 2 + (sortedDist b (j + 1)) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have hq := diag_quad a b i (j + 1)
    rw [hij1] at hq
    have hS : (((n - 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) / 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hdiff : ((i : ℝ) - ((j + 1 : ℕ) : ℝ)) / 2 = -((d : ℝ) + 1) / 2 := by
      have h2 : (2 : ℝ) * (i : ℝ) = (n : ℝ) - 2 - (d : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h2i
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
        push_cast at this; linarith
      have h3 : (2 : ℝ) * (j : ℝ) = (n : ℝ) - 2 + (d : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h2j
        push_cast at this
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this; linarith
      push_cast; linarith
    have hcomb1 : (((n - 1 : ℕ) : ℝ) + 1) / 2 +
        (-1 : ℝ) ^ i * (a - 1 / 4) + (-1 : ℝ) ^ (j + 1) * (b - 1 / 4) = (n : ℝ) / 2 - W := by
      linarith only [hS, hsign1.1]
    have hcomb2 : |((i : ℝ) - ((j + 1 : ℕ) : ℝ)) / 2 +
        (-1 : ℝ) ^ i * (a - 1 / 4) - (-1 : ℝ) ^ (j + 1) * (b - 1 / 4)| ≤ ((d : ℝ) + 2) / 2 := by
      have heq : ((i : ℝ) - ((j + 1 : ℕ) : ℝ)) / 2 +
          (-1 : ℝ) ^ i * (a - 1 / 4) - (-1 : ℝ) ^ (j + 1) * (b - 1 / 4) =
          -((d : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * tw := by linarith only [hdiff, hsign1.2]
      rw [heq]
      have h1 : |(-1 : ℝ) ^ i * tw| = |tw| := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have h2 : |-((d : ℝ) + 1) / 2| = ((d : ℝ) + 1) / 2 := by
        rw [show -((d : ℝ) + 1) / 2 = -(((d : ℝ) + 1) / 2) by ring, abs_neg,
          abs_of_nonneg (by positivity)]
      calc |-((d : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * tw|
          ≤ |-((d : ℝ) + 1) / 2| + |(-1 : ℝ) ^ i * tw| := abs_add_le _ _
        _ ≤ ((d : ℝ) + 2) / 2 := by rw [h1, h2]; linarith only [htw_le]
    have hsq2 : (((i : ℝ) - ((j + 1 : ℕ) : ℝ)) / 2 +
        (-1 : ℝ) ^ i * (a - 1 / 4) - (-1 : ℝ) ^ (j + 1) * (b - 1 / 4)) ^ 2 ≤
        (((d : ℝ) + 2) / 2) ^ 2 := by
      have hle := abs_le.1 hcomb2; nlinarith only [hle]
    rw [hcomb1] at hq
    nlinarith only [hq, hsq2, hD_cast, hW_le, hW_pos, hnum1]
  have hout : (R : ℝ) ^ 2 < (sortedDist a (i + 1)) ^ 2 + (sortedDist b j) ^ 2 := by
    have hq := diag_quad a b (i + 1) j
    rw [hi1j] at hq
    have hS : (((n - 1 : ℕ) : ℝ) + 1) / 2 = (n : ℝ) / 2 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hdiff : (((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 = -((d : ℝ) - 1) / 2 := by
      have h2 : (2 : ℝ) * (i : ℝ) = (n : ℝ) - 2 - (d : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h2i
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at this
        push_cast at this; linarith only [this]
      have h3 : (2 : ℝ) * (j : ℝ) = (n : ℝ) - 2 + (d : ℝ) := by
        have := congrArg (Nat.cast (R := ℝ)) h2j
        push_cast at this
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this; linarith only [this]
      push_cast; linarith only [h2, h3]
    have hcomb1 : (((n - 1 : ℕ) : ℝ) + 1) / 2 +
        (-1 : ℝ) ^ (i + 1) * (a - 1 / 4) + (-1 : ℝ) ^ j * (b - 1 / 4) = (n : ℝ) / 2 + W := by
      linarith only [hS, hsign2.1]
    have hcomb2_le : (((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 +
        (-1 : ℝ) ^ (i + 1) * (a - 1 / 4) - (-1 : ℝ) ^ j * (b - 1 / 4) ≤ -((d : ℝ) - 2) / 2 := by
      have heq : (((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 +
          (-1 : ℝ) ^ (i + 1) * (a - 1 / 4) - (-1 : ℝ) ^ j * (b - 1 / 4) =
          -((d : ℝ) - 1) / 2 - (-1 : ℝ) ^ i * tw := by linarith only [hdiff, hsign2.2]
      rw [heq]
      have h1 : |(-1 : ℝ) ^ i * tw| ≤ 1 / 2 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact htw_le
      have h1' := (abs_le.1 h1).1
      linarith only [h1']
    have hd2_pos : 0 < ((d : ℝ) - 2) / 2 := by
      have hd3' : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd3
      linarith only [hd3']
    have hsq2 : (((d : ℝ) - 2) / 2) ^ 2 ≤
        ((((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 +
          (-1 : ℝ) ^ (i + 1) * (a - 1 / 4) - (-1 : ℝ) ^ j * (b - 1 / 4)) ^ 2 := by
      set Z : ℝ := (((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 +
          (-1 : ℝ) ^ (i + 1) * (a - 1 / 4) - (-1 : ℝ) ^ j * (b - 1 / 4)
      nlinarith only [hcomb2_le, hd2_pos]
    rw [hcomb1] at hq
    nlinarith only [hq, hsq2, hD_cast, hW_pos, hnum2]
  -- Contradiction with `lem:deficit`(iii): `c_i - c_{i+1} ≥ 2` at `i < k`
  have hci : ((j + 1 : ℕ) : ℤ) ≤ sortedColHeight R a b i :=
    (le_sortedColHeight_iff hab.1 hab.2 hj1_lt).2 hin
  have hci1 : sortedColHeight R a b (i + 1) < (j : ℤ) := by
    by_contra! hle
    have h1 := (le_sortedColHeight_iff hab.1 hab.2 hj_lt).1 hle
    linarith only [h1, hout]
  obtain ⟨k, hk_mem, _, _, _, ⟨hdrop, _⟩⟩ := (mem_maxSet_iff_deficit hR2 hab).1 hmem
  have hi_lt_k : i < k := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk_mem
    omega
  have := hdrop i hi_lt_k
  omega

/-! ### `thm:max-outer`: Outer box, diameter, and area upper bound -/

/-- Uniform bound on `max(W_+, W_-)` for `R ≥ 36`, giving `< 2.69 / √R < 3 / √R`. -/
private lemma max_W_lt_269 {R : ℕ} (hR : 36 ≤ R) {a b : ℝ} (hmem : (a, b) ∈ maxSet R) :
    max (WPlus R a b) (WMinus R a b) < (269 / 100 : ℝ) / Real.sqrt (R : ℝ) := by
  have hR12 : 12 ≤ R := by omega
  have hR_real : (36 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hsqrtR_ge6 : (6 : ℝ) ≤ Real.sqrt (R : ℝ) := by
    rw [show (6 : ℝ) = Real.sqrt 36 by norm_num]
    exact Real.sqrt_le_sqrt hR_real
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := by linarith
  have hsq8 := sqrt_eight_bounds
  have hm_gt : Real.sqrt 8 * (R : ℝ) - 1 < (m R : ℝ) := by
    linarith [sqrt_eight_mul_lt_m_add_one R]
  have hbound : ∀ n : ℕ, n = m R ∨ n = m R - 1 →
      max 65 (8 * Real.sqrt ((8 * R ^ 2 - n ^ 2 : ℕ) : ℝ) + 17) / (4 * (n : ℝ)) <
        (269 / 100 : ℝ) / Real.sqrt (R : ℝ) := by
    intro n hn
    have hn_le_m : n ≤ m R := by rcases hn with rfl | rfl <;> omega
    have hn_ge : Real.sqrt 8 * (R : ℝ) - 2 < (n : ℝ) := by
      rcases hn with rfl | rfl
      · linarith
      · have hm1 : 1 ≤ m R := by have := m_ge_two (by omega : 1 ≤ R); omega
        rw [Nat.cast_sub hm1]; simp; linarith
    have hn_lb : (277 / 100 : ℝ) * (R : ℝ) < (n : ℝ) := by nlinarith
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn_sq_lt : n ^ 2 < 8 * R ^ 2 :=
      lt_of_le_of_lt (Nat.pow_le_pow_left hn_le_m 2) (m_sq_lt R (by omega))
    have hD_cast : ((8 * R ^ 2 - n ^ 2 : ℕ) : ℝ) = 8 * (R : ℝ) ^ 2 - (n : ℝ) ^ 2 := by
      rw [Nat.cast_sub hn_sq_lt.le]; push_cast; rfl
    have hD_ub : ((8 * R ^ 2 - n ^ 2 : ℕ) : ℝ) < (1132 / 100 : ℝ) * (R : ℝ) := by
      rw [hD_cast]
      have hsq8_eq : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h0 : 0 ≤ Real.sqrt 8 * (R : ℝ) - 2 := by nlinarith only [hsq8.1, hR_real]
      nlinarith only [hn_ge, h0, hsq8_eq, hsq8.2, hR_real]
    have hsqrtD_ub : Real.sqrt ((8 * R ^ 2 - n ^ 2 : ℕ) : ℝ) < (337 / 100 : ℝ) * Real.sqrt (R : ℝ) := by
      have h1 : Real.sqrt ((8 * R ^ 2 - n ^ 2 : ℕ) : ℝ) <
          Real.sqrt (((337 / 100 : ℝ) * Real.sqrt (R : ℝ)) ^ 2) := by
        apply Real.sqrt_lt_sqrt (Nat.cast_nonneg _)
        rw [mul_pow, Real.sq_sqrt (by linarith)]
        nlinarith
      rwa [Real.sqrt_sq (by positivity)] at h1
    have hnum_ub : max 65 (8 * Real.sqrt ((8 * R ^ 2 - n ^ 2 : ℕ) : ℝ) + 17) <
        (298 / 10 : ℝ) * Real.sqrt (R : ℝ) := by
      refine max_lt (by nlinarith) (by nlinarith)
    rw [div_lt_div_iff₀ (by positivity) hsqrtR_pos]
    have hsqR : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) :=
      Real.mul_self_sqrt (by linarith)
    nlinarith
  refine max_lt ?_ ?_
  · have h := diag_drop_bound hR12 hmem (Or.inr rfl)
    have hne : m R - 1 ≠ m R := by have := m_ge_two (by omega : 1 ≤ R); omega
    rw [if_neg hne] at h
    exact lt_trans h (hbound (m R - 1) (Or.inr rfl))
  · have h := diag_drop_bound hR12 hmem (Or.inl rfl)
    rw [if_pos rfl] at h
    exact lt_trans h (hbound (m R) (Or.inl rfl))

/-- `thm:max-outer`(a): for every `R ≥ 1` and `(a, b) ∈ 𝓜_R`,
`|u| + |v| < 3 / √R`, `‖(a, b) - (1/4, 1/4)‖₂ < 3 / √R`, and `diam(𝓜_R) < 6 / √R`. -/
theorem max_outer_a {R : ℕ} (hR : 1 ≤ R) :
    (∀ a b : ℝ, (a, b) ∈ maxSet R →
      |a - 1 / 4| + |b - 1 / 4| < 3 / Real.sqrt (R : ℝ) ∧
      euclidDist (a, b) (1 / 4, 1 / 4) < 3 / Real.sqrt (R : ℝ)) ∧
    euclidDiam (maxSet R) < 6 / Real.sqrt (R : ℝ) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  have h1 : ∀ a b : ℝ, (a, b) ∈ maxSet R →
      |a - 1 / 4| + |b - 1 / 4| < 3 / Real.sqrt (R : ℝ) ∧
      euclidDist (a, b) (1 / 4, 1 / 4) < 3 / Real.sqrt (R : ℝ) := by
    intro a b hmem
    have hl1 : |a - 1 / 4| + |b - 1 / 4| < 3 / Real.sqrt (R : ℝ) := by
      by_cases hR35 : R ≤ 35
      · have hle : |a - 1 / 4| + |b - 1 / 4| ≤ 1 / 2 := by
          linarith [abs_sub_quarter_le_of_mem_Icc hmem.1.1, abs_sub_quarter_le_of_mem_Icc hmem.1.2]
        have hsqrt_le : Real.sqrt (R : ℝ) < 6 := by
          rw [show (6 : ℝ) = Real.sqrt 36 by norm_num]
          apply Real.sqrt_lt_sqrt hR_pos.le
          exact_mod_cast (show R < 36 by omega)
        have hhalf : (1 / 2 : ℝ) < 3 / Real.sqrt (R : ℝ) := by
          rw [lt_div_iff₀ hsqrtR_pos]; linarith
        linarith
      · have h269 := max_W_lt_269 (by omega) hmem
        rw [max_WPlus_WMinus] at h269
        have : (269 / 100 : ℝ) / Real.sqrt (R : ℝ) < 3 / Real.sqrt (R : ℝ) :=
          div_lt_div_of_pos_right (by norm_num) hsqrtR_pos
        linarith
    have hl2 : euclidDist (a, b) (1 / 4, 1 / 4) ≤ |a - 1 / 4| + |b - 1 / 4| := by
      unfold euclidDist
      have h0 : 0 ≤ |a - 1 / 4| + |b - 1 / 4| := by positivity
      rw [← Real.sqrt_sq h0]
      apply Real.sqrt_le_sqrt
      have hs1 : (a - 1 / 4) ^ 2 = |a - 1 / 4| ^ 2 := (sq_abs _).symm
      have hs2 : (b - 1 / 4) ^ 2 = |b - 1 / 4| ^ 2 := (sq_abs _).symm
      nlinarith [abs_nonneg (a - 1 / 4), abs_nonneg (b - 1 / 4)]
    exact ⟨hl1, lt_of_le_of_lt hl2 hl1⟩
  refine ⟨h1, ?_⟩
  by_cases hR35 : R ≤ 35
  · have hle : euclidDiam (maxSet R) ≤ 1 / Real.sqrt 2 := by
      refine euclidDiam_le (by positivity) fun p hp q hq => ?_
      unfold euclidDist
      have h1 : (p.1 - q.1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [hp.1.1.1, hp.1.1.2, hq.1.1.1, hq.1.1.2]
      have h2 : (p.2 - q.2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
        nlinarith [hp.1.2.1, hp.1.2.2, hq.1.2.1, hq.1.2.2]
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt 2),
        div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      apply Real.sqrt_le_sqrt
      nlinarith
    have hlt : 1 / Real.sqrt 2 < 6 / Real.sqrt (R : ℝ) := by
      rw [div_lt_div_iff₀ (Real.sqrt_pos.2 (by norm_num)) hsqrtR_pos]
      have hsq : Real.sqrt (R : ℝ) ^ 2 < (6 * Real.sqrt 2) ^ 2 := by
        rw [Real.sq_sqrt hR_pos.le, mul_pow, Real.sq_sqrt (by norm_num)]
        have : (R : ℝ) ≤ 35 := by exact_mod_cast hR35
        linarith
      nlinarith [Real.sqrt_nonneg (R : ℝ), Real.sqrt_nonneg 2]
    exact lt_of_le_of_lt hle hlt
  · have hle : euclidDiam (maxSet R) ≤ (538 / 100 : ℝ) / Real.sqrt (R : ℝ) := by
      refine euclidDiam_le (by positivity) fun p hp q hq => ?_
      have hp' := max_W_lt_269 (by omega) hp
      have hq' := max_W_lt_269 (by omega) hq
      rw [euclidDist_eq_W_diff R p q]
      have h1 : |wPlus R p.1 p.2 - wPlus R q.1 q.2| ≤ (538 / 100 : ℝ) / Real.sqrt (R : ℝ) := by
        have hp1 : |wPlus R p.1 p.2| < (269 / 100 : ℝ) / Real.sqrt (R : ℝ) :=
          lt_of_le_of_lt (le_max_left _ _) hp'
        have hq1 : |wPlus R q.1 q.2| < (269 / 100 : ℝ) / Real.sqrt (R : ℝ) :=
          lt_of_le_of_lt (le_max_left _ _) hq'
        have hsum : (269 / 100 : ℝ) / Real.sqrt (R : ℝ) + (269 / 100 : ℝ) / Real.sqrt (R : ℝ) =
            (538 / 100 : ℝ) / Real.sqrt (R : ℝ) := by ring
        linarith [abs_sub (wPlus R p.1 p.2) (wPlus R q.1 q.2)]
      have h2 : |wMinus R p.1 p.2 - wMinus R q.1 q.2| ≤ (538 / 100 : ℝ) / Real.sqrt (R : ℝ) := by
        have hp2 : |wMinus R p.1 p.2| < (269 / 100 : ℝ) / Real.sqrt (R : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hp'
        have hq2 : |wMinus R q.1 q.2| < (269 / 100 : ℝ) / Real.sqrt (R : ℝ) :=
          lt_of_le_of_lt (le_max_right _ _) hq'
        have hsum : (269 / 100 : ℝ) / Real.sqrt (R : ℝ) + (269 / 100 : ℝ) / Real.sqrt (R : ℝ) =
            (538 / 100 : ℝ) / Real.sqrt (R : ℝ) := by ring
        linarith [abs_sub (wMinus R p.1 p.2) (wMinus R q.1 q.2)]
      set B := (538 / 100 : ℝ) / Real.sqrt (R : ℝ)
      have hs1 : (wPlus R p.1 p.2 - wPlus R q.1 q.2) ^ 2 ≤ B ^ 2 := by
        have := abs_le.1 h1; nlinarith
      have hs2 : (wMinus R p.1 p.2 - wMinus R q.1 q.2) ^ 2 ≤ B ^ 2 := by
        have := abs_le.1 h2; nlinarith
      rw [← Real.sqrt_sq (by positivity : 0 ≤ B)]
      apply Real.sqrt_le_sqrt
      nlinarith
    have hlt : (538 / 100 : ℝ) / Real.sqrt (R : ℝ) < 6 / Real.sqrt (R : ℝ) :=
      div_lt_div_of_pos_right (by norm_num) hsqrtR_pos
    exact lt_of_le_of_lt hle hlt

set_option maxHeartbeats 600000 in
/-- Exact `W_+` bound from `lem:deficit`(ii) for `R ≥ 2`: `W_+ < (Δ_+ + 5) / (4(m + 1))`. -/
theorem WPlus_lt_deltaPlus {R : ℕ} (hR : 2 ≤ R) {a b : ℝ} (hmem : (a, b) ∈ maxSet R) :
    WPlus R a b < ((deltaPlus R : ℝ) + 5) / (4 * ((m R : ℝ) + 1)) := by
  have hR1 : 1 ≤ R := by omega
  have hab : (a, b) ∈ Omega := hmem.1
  have hm5 : 5 ≤ m R := m_ge_five hR
  have hm_lt : m R < 3 * R := m_lt_three_mul hR1
  obtain ⟨_, _, _, _, ⟨hii, _⟩, _⟩ := (mem_maxSet_iff_deficit hR hab).1 hmem
  have hdiag := (colHeight_sum_le_iff_diag_out hR1 hab).1 hii
  have hdp_cast : (deltaPlus R : ℝ) = ((m R : ℝ) + 1) ^ 2 - 8 * (R : ℝ) ^ 2 := by
    rw [deltaPlus, Nat.cast_sub (eight_sq_lt_m_succ_sq R).le]; push_cast; rfl
  have htest : ∀ i j : ℕ, i < 2 * R → j < 2 * R → i + j = m R →
      0 < (deltaPlus R : ℝ) / 4 + ((m R : ℝ) + 1) * ((-1 : ℝ) ^ i * wPlus R a b) +
        (WPlus R a b) ^ 2 + (((i : ℝ) - (j : ℝ)) / 2 + (-1 : ℝ) ^ i * wMinus R a b) ^ 2 := by
    intro i j hi hj hij
    have hout := hdiag i j hi hj hij
    have hq := diag_quad a b i j
    have hpar : Even (i + j) ↔ Even (m R) := by rw [hij]
    have hs := sign_combo_same_parity R a b hpar
    have hWsq : ((-1 : ℝ) ^ i * wPlus R a b) ^ 2 = (WPlus R a b) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm i 2, pow_mul, neg_one_sq, one_pow, one_mul, WPlus, sq_abs]
    rw [hij] at hq
    have hcomb1 : (((m R : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * (a - 1 / 4) +
        (-1 : ℝ) ^ j * (b - 1 / 4)) ^ 2 =
        ((m R : ℝ) + 1) ^ 2 / 4 + ((m R : ℝ) + 1) * ((-1 : ℝ) ^ i * wPlus R a b) +
        (WPlus R a b) ^ 2 := by
      have : ((m R : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * (a - 1 / 4) + (-1 : ℝ) ^ j * (b - 1 / 4) =
          ((m R : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * wPlus R a b := by linarith [hs.1]
      rw [this]; nlinarith [hWsq]
    have hcomb2 : ((i : ℝ) - (j : ℝ)) / 2 + (-1 : ℝ) ^ i * (a - 1 / 4) -
        (-1 : ℝ) ^ j * (b - 1 / 4) = ((i : ℝ) - (j : ℝ)) / 2 + (-1 : ℝ) ^ i * wMinus R a b := by
      linarith [hs.2]
    rw [hcomb1, hcomb2] at hq
    linarith
  have hkey : ((m R : ℝ) + 1) * WPlus R a b < ((deltaPlus R : ℝ) + 5) / 4 := by
    have hWp_le := WPlus_le_half (R := R) hab
    have hWm_le := WMinus_le_half (R := R) hab
    rcases Nat.even_or_odd (m R) with ⟨l, hl⟩ | ⟨l, hl⟩
    · have hl2 : m R = 2 * l := by omega
      have hl3 : 3 ≤ l := by omega
      have hR3 : 3 ≤ R := by
        by_contra! hle
        have hR2 : R = 2 := by omega
        subst hR2
        have hm5_eq : m 2 = 5 := by
          unfold m
          apply le_antisymm
          · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
            have hsq : (Real.sqrt 8 * (2 : ℝ)) ^ 2 < (6 : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
            push_cast; nlinarith [Real.sqrt_nonneg 8]
          · exact m_ge_five (by omega)
        omega
      have hl1_lt : l + 1 < 2 * R := by omega
      by_cases hsign : (-1 : ℝ) ^ l * wPlus R a b ≤ 0
      · have hneg : (-1 : ℝ) ^ l * wPlus R a b = -WPlus R a b := by
          unfold WPlus
          have h1 : |(-1 : ℝ) ^ l * wPlus R a b| = |wPlus R a b| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [← h1, abs_of_nonpos hsign]; ring
        have ht := htest l l (by omega) (by omega) (by omega)
        rw [hneg, sub_self, zero_div, zero_add] at ht
        have hsum_sq : (WPlus R a b) ^ 2 + ((-1 : ℝ) ^ l * wMinus R a b) ^ 2 ≤ 1 / 2 := by
          have h1 : ((-1 : ℝ) ^ l * wMinus R a b) ^ 2 = (WMinus R a b) ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul, neg_one_sq, one_pow, one_mul,
              WMinus, sq_abs]
          have hWp0 : 0 ≤ WPlus R a b := abs_nonneg _
          have hWm0 : 0 ≤ WMinus R a b := abs_nonneg _
          rw [h1]; nlinarith only [hWp_le, hWm_le, hWp0, hWm0]
        linarith
      · push_neg at hsign
        have hpow_m : (-1 : ℝ) ^ (l - 1) = -((-1 : ℝ) ^ l) := by
          have h1 : l = (l - 1) + 1 := by omega
          conv_rhs => rw [h1, pow_succ]
          ring
        have hpow_p : (-1 : ℝ) ^ (l + 1) = -((-1 : ℝ) ^ l) := by rw [pow_succ]; ring
        have hneg_m : (-1 : ℝ) ^ (l - 1) * wPlus R a b = -WPlus R a b := by
          unfold WPlus
          have h1 : |(-1 : ℝ) ^ l * wPlus R a b| = |wPlus R a b| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [hpow_m, ← h1, abs_of_pos hsign]; ring
        have hneg_p : (-1 : ℝ) ^ (l + 1) * wPlus R a b = -WPlus R a b := by
          rw [hpow_p, ← hpow_m]; exact hneg_m
        have hlm_cast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hwm_abs : |(-1 : ℝ) ^ (l - 1) * wMinus R a b| ≤ 1 / 2 := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hWm_le
        rcases le_or_gt 0 ((-1 : ℝ) ^ (l - 1) * wMinus R a b) with hw0 | hw0
        · have ht := htest (l - 1) (l + 1) (by omega) hl1_lt (by omega)
          rw [hneg_m, hlm_cast] at ht
          push_cast at ht
          have hdiff_eq : ((l : ℝ) - 1 - ((l : ℝ) + 1)) / 2 = -1 := by ring
          rw [hdiff_eq] at ht
          have hsq1 : (-1 + (-1 : ℝ) ^ (l - 1) * wMinus R a b) ^ 2 ≤ 1 := by
            have := (abs_le.1 hwm_abs).2; nlinarith
          nlinarith [abs_nonneg (wPlus R a b)]
        · have ht := htest (l + 1) (l - 1) hl1_lt (by omega) (by omega)
          rw [hneg_p, hlm_cast, hpow_p, ← hpow_m] at ht
          push_cast at ht
          have hdiff_eq : ((l : ℝ) + 1 - ((l : ℝ) - 1)) / 2 = 1 := by ring
          rw [hdiff_eq] at ht
          have hsq1 : (1 + (-1 : ℝ) ^ (l - 1) * wMinus R a b) ^ 2 ≤ 1 := by
            have := (abs_le.1 hwm_abs).1; nlinarith
          nlinarith [abs_nonneg (wPlus R a b)]
    · have hl2 : 2 ≤ l := by omega
      have hl1_lt : l + 1 < 2 * R := by omega
      have hpow_p : (-1 : ℝ) ^ (l + 1) = -((-1 : ℝ) ^ l) := by rw [pow_succ]; ring
      have hwm_abs : |(-1 : ℝ) ^ l * wMinus R a b| ≤ 1 / 2 := by
        rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact hWm_le
      by_cases hsign : (-1 : ℝ) ^ l * wPlus R a b ≤ 0
      · have hneg : (-1 : ℝ) ^ l * wPlus R a b = -WPlus R a b := by
          unfold WPlus
          have h1 : |(-1 : ℝ) ^ l * wPlus R a b| = |wPlus R a b| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [← h1, abs_of_nonpos hsign]; ring
        have ht := htest l (l + 1) (by omega) hl1_lt (by omega)
        rw [hneg] at ht
        push_cast at ht
        have hdiff_eq : ((l : ℝ) - ((l : ℝ) + 1)) / 2 = -(1 / 2) := by ring
        rw [hdiff_eq] at ht
        have hsq1 : (-(1 / 2) + (-1 : ℝ) ^ l * wMinus R a b) ^ 2 ≤ 1 := by
          have := abs_le.1 hwm_abs; nlinarith
        nlinarith [abs_nonneg (wPlus R a b)]
      · push_neg at hsign
        have hneg : (-1 : ℝ) ^ (l + 1) * wPlus R a b = -WPlus R a b := by
          unfold WPlus
          have h1 : |(-1 : ℝ) ^ l * wPlus R a b| = |wPlus R a b| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          rw [hpow_p, ← h1, abs_of_pos hsign]; ring
        have ht := htest (l + 1) l hl1_lt (by omega) (by omega)
        rw [hneg, hpow_p] at ht
        push_cast at ht
        have hdiff_eq : ((l : ℝ) + 1 - (l : ℝ)) / 2 = 1 / 2 := by ring
        rw [hdiff_eq] at ht
        have hsq1 : (1 / 2 + -((-1 : ℝ) ^ l) * wMinus R a b) ^ 2 ≤ 1 := by
          have := abs_le.1 hwm_abs; nlinarith
        nlinarith [abs_nonneg (wPlus R a b)]
  rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((m R : ℝ) + 1))]
  linarith

/-- Exact `W_-` bound for `R ≥ 12`: `W_- < 9 √Δ_- / m`. -/
theorem WMinus_lt_nine_sqrt_deltaMinus {R : ℕ} (hR : 12 ≤ R) {a b : ℝ} (hmem : (a, b) ∈ maxSet R) :
    WMinus R a b < 9 * Real.sqrt (deltaMinus R : ℝ) / (m R : ℝ) := by
  have h := diag_drop_bound hR hmem (Or.inl rfl)
  rw [if_pos rfl] at h
  have h4 : (4 : ℝ) ≤ (deltaMinus R : ℝ) := by exact_mod_cast four_le_deltaMinus (by omega)
  have hsq2 : (2 : ℝ) ≤ Real.sqrt (deltaMinus R : ℝ) := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt h4
  have hm_pos : (0 : ℝ) < (m R : ℝ) := by exact_mod_cast (show 0 < m R by have := m_ge_two (by omega : 1 ≤ R); omega)
  have hnum : max 65 (8 * Real.sqrt (deltaMinus R : ℝ) + 17) < 36 * Real.sqrt (deltaMinus R : ℝ) :=
    max_lt (by linarith) (by linarith)
  have hlt : max 65 (8 * Real.sqrt (deltaMinus R : ℝ) + 17) / (4 * (m R : ℝ)) <
      9 * Real.sqrt (deltaMinus R : ℝ) / (m R : ℝ) := by
    rw [div_lt_div_iff₀ (by positivity) hm_pos]
    nlinarith
  exact lt_trans h hlt

/-- `thm:max-outer`(b): for every `R ≥ 1` and `(a, b) ∈ 𝓜_R`,
`W_+ < 3 min(R^(-1/2), 1 - θ_R)` and `W_- < 8 √(θ_R / R)`. -/
theorem max_outer_b {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (hmem : (a, b) ∈ maxSet R) :
    WPlus R a b < 3 * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) ∧
    WMinus R a b < 8 * Real.sqrt (theta R / (R : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  have hrpow : (R : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (R : ℝ) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
      ← Real.sqrt_eq_rpow, one_div]
  constructor
  · rw [hrpow, mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3)]
    refine lt_min ?_ ?_
    · have h1 := (max_outer_a hR).1 a b hmem
      have hle : WPlus R a b ≤ |a - 1 / 4| + |b - 1 / 4| := by
        rw [← max_WPlus_WMinus R a b]; exact le_max_left _ _
      linarith [show 3 * (1 / Real.sqrt (R : ℝ)) = 3 / Real.sqrt (R : ℝ) by ring]
    · by_cases hR1 : R = 1
      · subst hR1
        have hle := WPlus_le_half (R := 1) hmem.1
        have hm1 : m 1 = 2 := by
          unfold m
          apply le_antisymm
          · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
            have hsq := sqrt_eight_bounds.2; push_cast; linarith
          · exact m_ge_two le_rfl
        have hθ : theta 1 = Real.sqrt 8 - 2 := by unfold theta; rw [hm1]; simp
        have hsq8 := sqrt_eight_bounds.2
        linarith
      · have hR2 : 2 ≤ R := by omega
        have hwp := WPlus_lt_deltaPlus hR2 hmem
        have h1 : (1 : ℝ) ≤ (deltaPlus R : ℝ) := by exact_mod_cast one_le_deltaPlus R
        have hm_pos : (0 : ℝ) < (m R : ℝ) + 1 := by positivity
        have hdp_eq := deltaPlus_cast_eq R
        have hlt_m : Real.sqrt 8 * (R : ℝ) < (m R : ℝ) + 1 := sqrt_eight_mul_lt_m_add_one R
        have h1θ_pos : 0 < 1 - theta R := by linarith [theta_lt_one R]
        have hdp_ub : (deltaPlus R : ℝ) < 2 * ((m R : ℝ) + 1) * (1 - theta R) := by nlinarith
        have hstep : ((deltaPlus R : ℝ) + 5) / (4 * ((m R : ℝ) + 1)) < 3 * (1 - theta R) := by
          rw [div_lt_iff₀ (by positivity)]
          nlinarith
        exact lt_trans hwp hstep
  · by_cases hR11 : R ≤ 11
    · have hle := WMinus_le_half (R := R) hmem.1
      have hθ := diophantine_lb_theta hR
      have hsq2 := sqrt_two_bounds.2
      have hR_le11 : (R : ℝ) ≤ 11 := by exact_mod_cast hR11
      have hsq : (1 / 2 : ℝ) ^ 2 < (8 * Real.sqrt (theta R / (R : ℝ))) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (div_nonneg (theta_pos hR).le hR_pos.le)]
        have h1 : 1 / (Real.sqrt 2 * (R : ℝ) ^ 2) < theta R / (R : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hR_pos]
          have := (div_lt_iff₀ (by positivity : 0 < Real.sqrt 2 * (R : ℝ))).1 hθ
          nlinarith
        have h2 : (1 / 4 : ℝ) < 64 / (Real.sqrt 2 * (R : ℝ) ^ 2) := by
          rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
          nlinarith
        have h3 : 64 * (1 / (Real.sqrt 2 * (R : ℝ) ^ 2)) = 64 / (Real.sqrt 2 * (R : ℝ) ^ 2) := by
          ring
        linarith
      nlinarith [Real.sqrt_nonneg (theta R / (R : ℝ))]
    · have hR12 : 12 ≤ R := by omega
      have h9 := WMinus_lt_nine_sqrt_deltaMinus hR12 hmem
      have hsq8 := sqrt_eight_bounds
      have hR_ge12 : (12 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR12
      have hm_lb : (97 / 100 : ℝ) * Real.sqrt 8 * (R : ℝ) < (m R : ℝ) := by
        have := sqrt_eight_mul_lt_m_add_one R
        nlinarith
      have hdm_ub : (deltaMinus R : ℝ) < 2 * Real.sqrt 8 * (R : ℝ) * theta R := by
        rw [deltaMinus_cast_eq hR]
        have hm_lt : (m R : ℝ) < Real.sqrt 8 * (R : ℝ) := by
          have := theta_pos hR; unfold theta at this; linarith
        nlinarith [theta_pos hR]
      have hm_pos : (0 : ℝ) < (m R : ℝ) := by
        have hpos : 0 < (97 / 100 : ℝ) * Real.sqrt 8 * (R : ℝ) := by positivity
        linarith
      have hsq : (9 * Real.sqrt (deltaMinus R : ℝ) / (m R : ℝ)) ^ 2 <
          (8 * Real.sqrt (theta R / (R : ℝ))) ^ 2 := by
        rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _),
          Real.sq_sqrt (div_nonneg (theta_pos hR).le hR_pos.le)]
        rw [div_lt_iff₀ (sq_pos_of_pos hm_pos)]
        have h1 : (97 / 100 : ℝ) ^ 2 * 8 * (R : ℝ) ^ 2 < (m R : ℝ) ^ 2 := by
          have hsq8_eq : Real.sqrt 8 ^ 2 = 8 := Real.sq_sqrt (by norm_num)
          have hpos1 : 0 < (97 / 100 : ℝ) * Real.sqrt 8 * (R : ℝ) := by positivity
          nlinarith
        have h2 : 81 * (2 * Real.sqrt 8 * (R : ℝ) * theta R) <
            64 * (theta R / (R : ℝ)) * ((97 / 100 : ℝ) ^ 2 * 8 * (R : ℝ) ^ 2) := by
          have hsimp : 64 * (theta R / (R : ℝ)) * ((97 / 100 : ℝ) ^ 2 * 8 * (R : ℝ) ^ 2) =
              64 * (97 / 100 : ℝ) ^ 2 * 8 * (R : ℝ) * theta R := by
            field_simp [hR_pos.ne']
          rw [hsimp]
          have hθ_pos := theta_pos hR
          nlinarith
        have h3 : 64 * (theta R / (R : ℝ)) * ((97 / 100 : ℝ) ^ 2 * 8 * (R : ℝ) ^ 2) <
            64 * (theta R / (R : ℝ)) * (m R : ℝ) ^ 2 := by
          have hpos : 0 < 64 * (theta R / (R : ℝ)) := by
            have := theta_pos hR; positivity
          nlinarith
        nlinarith
      have hlt : 9 * Real.sqrt (deltaMinus R : ℝ) / (m R : ℝ) <
          8 * Real.sqrt (theta R / (R : ℝ)) := by
        nlinarith [Real.sqrt_nonneg (deltaMinus R : ℝ), Real.sqrt_nonneg (theta R / (R : ℝ)),
          div_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (Real.sqrt_nonneg (deltaMinus R : ℝ))) hm_pos.le]
      exact lt_trans h9 hlt

/-- `thm:max-outer`(c): Lebesgue area upper bound
`area(𝓜_R) ≤ 48 √(θ_R / R) min(R^(-1/2), 1 - θ_R)`. -/
theorem max_outer_c {R : ℕ} (hR : 1 ≤ R) :
    (volume : Measure (ℝ × ℝ)).real (maxSet R) ≤
      48 * Real.sqrt (theta R / (R : ℝ)) * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) := by
  set A : ℝ := 3 * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R)
  set B : ℝ := 8 * Real.sqrt (theta R / (R : ℝ))
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hA : 0 ≤ A := by
    dsimp only [A]
    refine mul_nonneg (by norm_num) (le_min (Real.rpow_nonneg hR_pos.le _) ?_)
    linarith [theta_lt_one R]
  have hB : 0 ≤ B := by positivity
  have hsub : maxSet R ⊆ rotRect R A B := fun p hp => max_outer_b hR hp
  have hfin : (volume : Measure (ℝ × ℝ)) (rotRect R A B) ≠ ⊤ := by
    rw [volume_rotRect R hA hB]; exact ENNReal.ofReal_ne_top
  have hmono := measureReal_mono hsub hfin
  rw [volume_real_rotRect R hA hB] at hmono
  calc (volume : Measure (ℝ × ℝ)).real (maxSet R)
      ≤ 2 * A * B := hmono
    _ = 48 * Real.sqrt (theta R / (R : ℝ)) * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) := by
        dsimp only [A, B]; ring

end LatticeDisk.Maximisers
