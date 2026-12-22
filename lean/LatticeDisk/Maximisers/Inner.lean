import LatticeDisk.Maximisers.Outer

/-!
# Inner rectangle and matching lower bounds (`thm:max-inner`)

Proves Theorem `thm:max-inner` of `paper/main.tex`:
for every integer `R ≥ 1` and every field `F`, the rotated open rectangle
`innerRect R = {(1/4 + u, 1/4 + v) : W_+ < min(1/(10√R), Δ_+/(4(m+1))), W_- < √Δ_- / (10m)}`
is contained in `𝓜_R ∩ (0, 1/2)²`, yielding the matching area and diameter lower bounds
`area(𝓜_R) ≥ area(𝓡_R) > 0.016 √(θ_R / R) min(R^(-1/2), 1 - θ_R)` and
`diam(𝓜_R) ≥ diam(𝓡_R) > 0.08 / √R`.
-/

namespace LatticeDisk.Maximisers

open LatticeDisk MeasureTheory

/-- Half-width `A_R = min(1 / (10 √R), Δ_+ / (4(m + 1)))` of the inner rectangle `𝓡_R`. -/
noncomputable def innerA (R : ℕ) : ℝ :=
  min (1 / (10 * Real.sqrt (R : ℝ))) ((deltaPlus R : ℝ) / (4 * ((m R : ℝ) + 1)))

/-- Half-width `B_R = √Δ_- / (10 m)` of the inner rectangle `𝓡_R`. -/
noncomputable def innerB (R : ℕ) : ℝ :=
  Real.sqrt (deltaMinus R : ℝ) / (10 * (m R : ℝ))

/-- The rotated open inner rectangle `𝓡_R` of `thm:max-inner`. -/
def innerRect (R : ℕ) : Set (ℝ × ℝ) :=
  rotRect R (innerA R) (innerB R)

lemma innerA_pos {R : ℕ} (hR : 1 ≤ R) : 0 < innerA R := by
  unfold innerA
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hdp_pos : (0 : ℝ) < (deltaPlus R : ℝ) := by exact_mod_cast one_le_deltaPlus R
  refine lt_min (by positivity) (by positivity)

lemma innerB_pos {R : ℕ} (hR : 1 ≤ R) : 0 < innerB R := by
  unfold innerB
  have hdm_pos : (0 : ℝ) < (deltaMinus R : ℝ) := by
    exact_mod_cast (show 0 < deltaMinus R by have := four_le_deltaMinus hR; omega)
  have hm_pos : (0 : ℝ) < (m R : ℝ) := by
    exact_mod_cast (show 0 < m R by have := m_ge_two hR; omega)
  positivity

lemma mem_innerRect_swap {R : ℕ} {a b : ℝ} (h : (a, b) ∈ innerRect R) :
    (b, a) ∈ innerRect R := by
  refine ⟨?_, ?_⟩
  · rw [WPlus_swap]; exact h.1
  · rw [WMinus_swap]; exact h.2

private lemma m_eq_two_at_one : m 1 = 2 := by
  unfold m
  apply le_antisymm
  · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
    have hsq : (Real.sqrt 8 * (1 : ℝ)) ^ 2 < (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast; nlinarith [Real.sqrt_nonneg 8]
  · exact m_ge_two le_rfl

private lemma m_eq_five_at_two : m 2 = 5 := by
  unfold m
  apply le_antisymm
  · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
    have hsq : (Real.sqrt 8 * (2 : ℝ)) ^ 2 < (6 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
    push_cast; nlinarith [Real.sqrt_nonneg 8]
  · exact m_ge_five le_rfl

private lemma sqrt_eight_inner_bounds :
    (28284 / 10000 : ℝ) < Real.sqrt 8 ∧ Real.sqrt 8 < (28285 / 10000 : ℝ) := by
  constructor
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28284 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 28285 / 10000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

private lemma sqrt_deltaMinus_div_m_lt {R : ℕ} (hR : 2 ≤ R) :
    Real.sqrt (deltaMinus R : ℝ) / (m R : ℝ) < 1 / Real.sqrt (R : ℝ) := by
  have hR1 : 1 ≤ R := by omega
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hm_pos : (0 : ℝ) < (m R : ℝ) := by
    exact_mod_cast (show 0 < m R by have := m_ge_five hR; omega)
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  rw [div_lt_div_iff₀ hm_pos hsqrtR_pos, one_mul]
  suffices hsq : (deltaMinus R : ℝ) * (R : ℝ) < (m R : ℝ) ^ 2 by
    have h1 : (Real.sqrt (deltaMinus R : ℝ) * Real.sqrt (R : ℝ)) ^ 2 < (m R : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), Real.sq_sqrt hR_pos.le]
      exact hsq
    nlinarith [mul_nonneg (Real.sqrt_nonneg (deltaMinus R : ℝ)) (Real.sqrt_nonneg (R : ℝ))]
  by_cases hR2 : R = 2
  · subst hR2
    have hm5 := m_eq_five_at_two
    have hdm : deltaMinus 2 = 7 := by unfold deltaMinus; rw [hm5]; norm_num
    rw [hm5, hdm]; norm_num
  · have hR3 : (3 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 3 ≤ R by omega)
    have hsq8 := sqrt_eight_inner_bounds
    have hm_gt : Real.sqrt 8 * (R : ℝ) - 1 < (m R : ℝ) := by
      linarith [sqrt_eight_mul_lt_m_add_one R]
    have hdm_ub : (deltaMinus R : ℝ) < 2 * Real.sqrt 8 * (R : ℝ) := by
      rw [deltaMinus_cast_eq hR1]
      have hθ1 : theta R < 1 := theta_lt_one R
      have hm_le : (m R : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := m_le_sqrt_eight_mul R
      have hθ_pos := theta_pos hR1
      nlinarith
    have hm_lb : (249 / 100 : ℝ) * (R : ℝ) < (m R : ℝ) := by nlinarith
    nlinarith

private lemma innerRect_abs_sum_lt {R : ℕ} (hR : 2 ≤ R) {a b : ℝ} (h : (a, b) ∈ innerRect R) :
    |a - 1 / 4| + |b - 1 / 4| < 1 / (10 * Real.sqrt (R : ℝ)) := by
  rw [← max_WPlus_WMinus R a b]
  refine max_lt (lt_of_lt_of_le h.1 (min_le_left _ _)) ?_
  have hlt := sqrt_deltaMinus_div_m_lt hR
  have h1 : innerB R < 1 / (10 * Real.sqrt (R : ℝ)) := by
    unfold innerB
    have hm_pos : (0 : ℝ) < (m R : ℝ) := by
      exact_mod_cast (show 0 < m R by have := m_ge_five hR; omega)
    have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < R by omega))
    have hdiv := div_lt_div_of_pos_right hlt (by norm_num : (0 : ℝ) < 10)
    have heq1 : Real.sqrt (deltaMinus R : ℝ) / (m R : ℝ) / 10 =
        Real.sqrt (deltaMinus R : ℝ) / (10 * (m R : ℝ)) := by ring
    have heq2 : 1 / Real.sqrt (R : ℝ) / 10 = 1 / (10 * Real.sqrt (R : ℝ)) := by ring
    linarith
  exact lt_trans h.2 h1

private lemma innerRect_mem_openSquare {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (h : (a, b) ∈ innerRect R) :
    a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ b ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
  have hsum : |a - 1 / 4| + |b - 1 / 4| < 1 / 4 := by
    by_cases hR1 : R = 1
    · subst hR1
      rw [← max_WPlus_WMinus 1 a b]
      have hm2 := m_eq_two_at_one
      have hdm : deltaMinus 1 = 4 := by unfold deltaMinus; rw [hm2]; norm_num
      have hA : innerA 1 ≤ 1 / 10 := le_trans (min_le_left _ _) (by norm_num)
      have hB : innerB 1 = 1 / 10 := by unfold innerB; rw [hm2, hdm]; norm_num
      exact max_lt (by linarith [h.1]) (by linarith [h.2])
    · have hR2 : 2 ≤ R := by omega
      have hlt := innerRect_abs_sum_lt hR2 h
      have hsqrt : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hR)
      have h10 : 1 / (10 * Real.sqrt (R : ℝ)) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith
  have ha := abs_lt.1 (show |a - 1 / 4| < 1 / 4 by linarith [abs_nonneg (b - 1 / 4)])
  have hb := abs_lt.1 (show |b - 1 / 4| < 1 / 4 by linarith [abs_nonneg (a - 1 / 4)])
  exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

private lemma innerRect_sub_omega {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (h : (a, b) ∈ innerRect R) :
    (a, b) ∈ Omega := by
  have hop := innerRect_mem_openSquare hR h
  exact ⟨⟨hop.1.1.le, hop.1.2.le⟩, ⟨hop.2.1.le, hop.2.2.le⟩⟩

/-! ### Key step for `R ≥ 2`: no drop `≥ 2` before `⌊m/2⌋` -/

private lemma innerRect_no_diag_m {R : ℕ} (hR : 2 ≤ R) {a b : ℝ} (h : (a, b) ∈ innerRect R) :
    ∀ i < 2 * R, (i : ℤ) + sortedColHeight R a b i ≤ (m R : ℤ) - 1 := by
  have hR1 : 1 ≤ R := by omega
  have hab := innerRect_sub_omega hR1 h
  rw [colHeight_sum_le_iff_diag_out hR1 hab]
  intro i j _ _ hij
  have hq := diag_quad a b i j
  have hpar : Even (i + j) ↔ Even (m R) := by rw [hij]
  have hs := sign_combo_same_parity R a b hpar
  have hwp : WPlus R a b < (deltaPlus R : ℝ) / (4 * ((m R : ℝ) + 1)) :=
    lt_of_lt_of_le h.1 (min_le_right _ _)
  have hdp_cast : (deltaPlus R : ℝ) = ((m R : ℝ) + 1) ^ 2 - 8 * (R : ℝ) ^ 2 := by
    rw [deltaPlus, Nat.cast_sub (eight_sq_lt_m_succ_sq R).le]; push_cast; rfl
  have hm_pos : (0 : ℝ) < (m R : ℝ) + 1 := by positivity
  have hwp_mul : ((m R : ℝ) + 1) * WPlus R a b < (deltaPlus R : ℝ) / 4 := by
    have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((m R : ℝ) + 1))).1 hwp
    linarith
  have habs_sign : -WPlus R a b ≤ (-1 : ℝ) ^ i * wPlus R a b := by
    have h1 : |(-1 : ℝ) ^ i * wPlus R a b| = WPlus R a b := by
      unfold WPlus; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    linarith [(abs_le.1 h1.le).1]
  have hterm1 : ((m R : ℝ) + 1) ^ 2 / 4 - ((m R : ℝ) + 1) * WPlus R a b ≤
      ((((i + j : ℕ) : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * (a - 1 / 4) +
        (-1 : ℝ) ^ j * (b - 1 / 4)) ^ 2 := by
    have heq : (((i + j : ℕ) : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * (a - 1 / 4) +
        (-1 : ℝ) ^ j * (b - 1 / 4) = ((m R : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * wPlus R a b := by
      rw [hij]; linarith [hs.1]
    rw [heq]
    nlinarith [sq_nonneg ((-1 : ℝ) ^ i * wPlus R a b)]
  nlinarith [sq_nonneg (((i : ℝ) - (j : ℝ)) / 2 + (-1 : ℝ) ^ i * (a - 1 / 4) -
    (-1 : ℝ) ^ j * (b - 1 / 4))]

private lemma innerRect_attains_half {R : ℕ} (hR : 2 ≤ R) {a b : ℝ} (h : (a, b) ∈ innerRect R) :
    ((m R / 2 : ℕ) : ℤ) + sortedColHeight R a b (m R / 2) = (m R : ℤ) - 1 ∧
    1 ≤ sortedColHeight R a b (m R / 2) := by
  have hR1 : 1 ≤ R := by omega
  have hab := innerRect_sub_omega hR1 h
  have hm5 := m_ge_five hR
  have hm_lt := m_lt_three_mul hR1
  set l : ℕ := m R / 2
  set jl : ℕ := m R - 1 - l
  have hl_lt : l < 2 * R := by omega
  have hjl_lt : jl < 2 * R := by omega
  have hjl_ge1 : 1 ≤ jl := by omega
  have hsum_lj : l + jl = m R - 1 := by omega
  have hupper := innerRect_no_diag_m hR h l hl_lt
  -- Show `(l, jl)` lies inside the disk
  have hin : (sortedDist a l) ^ 2 + (sortedDist b jl) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have hq := diag_quad a b l jl
    have hpar : Even (l + jl) ↔ ¬ Even (m R) := by
      rw [hsum_lj]
      rcases Nat.even_or_odd (m R) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨fun ⟨q, hq⟩ _ => by omega, fun hn => absurd ⟨t, ht⟩ hn⟩
      · exact ⟨fun _ ⟨q, hq⟩ => by omega, fun _ => ⟨t, by omega⟩⟩
    have hs := sign_combo_opp_parity R a b hpar
    have hS : (((l + jl : ℕ) : ℝ) + 1) / 2 = (m R : ℝ) / 2 := by
      rw [hsum_lj, Nat.cast_sub (by omega)]; push_cast; ring
    have hdm_cast : (deltaMinus R : ℝ) = 8 * (R : ℝ) ^ 2 - (m R : ℝ) ^ 2 := by
      rw [deltaMinus, Nat.cast_sub (m_sq_lt R hR1).le]; push_cast; rfl
    have hm_pos : (0 : ℝ) < (m R : ℝ) := by exact_mod_cast (show 0 < m R by omega)
    have hwm_mul : (m R : ℝ) * WMinus R a b < Real.sqrt (deltaMinus R : ℝ) / 10 := by
      have h1 : WMinus R a b < Real.sqrt (deltaMinus R : ℝ) / (10 * (m R : ℝ)) := h.2
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 10 * (m R : ℝ))).1 h1
      linarith
    have hsum_abs : |a - 1 / 4| + |b - 1 / 4| < 1 / (10 * Real.sqrt (R : ℝ)) :=
      innerRect_abs_sum_lt hR h
    have hsqrtR : (14 / 10 : ℝ) < Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      apply Real.sqrt_lt_sqrt (by norm_num)
      have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      linarith
    have hW_lt_14 : WPlus R a b < 1 / 14 ∧ WMinus R a b < 1 / 14 := by
      have h14 : 1 / (10 * Real.sqrt (R : ℝ)) < 1 / 14 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      rw [← max_WPlus_WMinus R a b] at hsum_abs
      exact ⟨lt_trans (lt_of_le_of_lt (le_max_left _ _) hsum_abs) h14,
             lt_trans (lt_of_le_of_lt (le_max_right _ _) hsum_abs) h14⟩
    have h4 : (4 : ℝ) ≤ (deltaMinus R : ℝ) := by exact_mod_cast four_le_deltaMinus hR1
    have hsq_dm : Real.sqrt (deltaMinus R : ℝ) ≤ (deltaMinus R : ℝ) / 2 := by
      have h1 : Real.sqrt (deltaMinus R : ℝ) ^ 2 = (deltaMinus R : ℝ) :=
        Real.sq_sqrt (Nat.cast_nonneg _)
      have h2 : (2 : ℝ) ≤ Real.sqrt (deltaMinus R : ℝ) := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt h4
      nlinarith
    have hterm1 : ((((l + jl : ℕ) : ℝ) + 1) / 2 + (-1 : ℝ) ^ l * (a - 1 / 4) +
        (-1 : ℝ) ^ jl * (b - 1 / 4)) ^ 2 ≤ ((m R : ℝ) / 2 + WMinus R a b) ^ 2 := by
      have heq : (((l + jl : ℕ) : ℝ) + 1) / 2 + (-1 : ℝ) ^ l * (a - 1 / 4) +
          (-1 : ℝ) ^ jl * (b - 1 / 4) = (m R : ℝ) / 2 + (-1 : ℝ) ^ l * wMinus R a b := by
        linarith [hS, hs.1]
      rw [heq]
      have habs : |(-1 : ℝ) ^ l * wMinus R a b| = WMinus R a b := by
        unfold WMinus; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have hle := abs_le.1 habs.le
      have hW_nn : 0 ≤ WMinus R a b := abs_nonneg _
      nlinarith only [hle.1, hle.2, hm_pos, hW_nn]
    have hterm2 : (((l : ℝ) - (jl : ℝ)) / 2 + (-1 : ℝ) ^ l * (a - 1 / 4) -
        (-1 : ℝ) ^ jl * (b - 1 / 4)) ^ 2 ≤ (1 / 2 + WPlus R a b) ^ 2 := by
      have heq : ((l : ℝ) - (jl : ℝ)) / 2 + (-1 : ℝ) ^ l * (a - 1 / 4) -
          (-1 : ℝ) ^ jl * (b - 1 / 4) = ((l : ℝ) - (jl : ℝ)) / 2 + (-1 : ℝ) ^ l * wPlus R a b := by
        linarith [hs.2]
      rw [heq]
      have hdiff_le : |((l : ℝ) - (jl : ℝ)) / 2| ≤ 1 / 2 := by
        have hnat : l = jl ∨ l = jl + 1 := by omega
        rcases hnat with heq' | heq'
        · rw [heq']; norm_num
        · rw [heq']; push_cast; norm_num
      have habs : |(-1 : ℝ) ^ l * wPlus R a b| = WPlus R a b := by
        unfold WPlus; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      have htri : |((l : ℝ) - (jl : ℝ)) / 2 + (-1 : ℝ) ^ l * wPlus R a b| ≤ 1 / 2 + WPlus R a b := by
        calc |((l : ℝ) - (jl : ℝ)) / 2 + (-1 : ℝ) ^ l * wPlus R a b|
            ≤ |((l : ℝ) - (jl : ℝ)) / 2| + |(-1 : ℝ) ^ l * wPlus R a b| := abs_add_le _ _
          _ ≤ 1 / 2 + WPlus R a b := by rw [habs]; linarith
      have hle := abs_le.1 htri
      have hW_nn : 0 ≤ WPlus R a b := abs_nonneg _
      nlinarith only [hle.1, hle.2, hW_nn]
    have hW1_nonneg : 0 ≤ WPlus R a b := abs_nonneg _
    have hW2_nonneg : 0 ≤ WMinus R a b := abs_nonneg _
    have hW2_sq : WMinus R a b ^ 2 < 1 / 196 := by
      nlinarith only [hW_lt_14.2, hW2_nonneg]
    have hW1_sq : (1 / 2 + WPlus R a b) ^ 2 < 16 / 49 := by
      nlinarith only [hW_lt_14.1, hW1_nonneg]
    have hexp : ((m R : ℝ) / 2 + WMinus R a b) ^ 2 =
        (m R : ℝ) ^ 2 / 4 + (m R : ℝ) * WMinus R a b + WMinus R a b ^ 2 := by ring
    linarith only [hq, hterm1, hterm2, hexp, hdm_cast, hwm_mul, hsq_dm, h4, hW2_sq, hW1_sq]
  have hjl_le : (jl : ℤ) ≤ sortedColHeight R a b l :=
    (le_sortedColHeight_iff hab.1 hab.2 hjl_lt).2 hin
  exact ⟨by omega, by omega⟩

private lemma innerRect_no_double_drop {R : ℕ} (hR : 2 ≤ R) {a b : ℝ} (h : (a, b) ∈ innerRect R) :
    ∀ i < m R / 2, sortedColHeight R a b i - sortedColHeight R a b (i + 1) ≤ 1 := by
  have hR1 : 1 ≤ R := by omega
  have hab := innerRect_sub_omega hR1 h
  have hm5 := m_ge_five hR
  have hm_lt := m_lt_three_mul hR1
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  have hatt := innerRect_attains_half hR h
  have hdiag_le := innerRect_no_diag_m hR h
  have hsum_abs := innerRect_abs_sum_lt hR h
  have hsqrtR_ge : (14 / 10 : ℝ) < Real.sqrt (R : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
    apply Real.sqrt_lt_sqrt (by norm_num)
    have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    linarith
  have huv_lt10 : |a - 1 / 4| + |b - 1 / 4| < 1 / 10 := by
    have : 1 / (10 * Real.sqrt (R : ℝ)) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  intro i hi
  by_contra! hgt
  set c := sortedColHeight R a b
  have hi1_le : i + 1 ≤ m R / 2 := by omega
  have hci1_ge : 1 ≤ c (i + 1) := le_trans hatt.2 (sortedColHeight_antitone hab.1 hab.2 hi1_le)
  set j : ℕ := (c (i + 1) + 1).toNat
  have hj_cast : (j : ℤ) = c (i + 1) + 1 := by omega
  have hj1_le_ci : ((j + 1 : ℕ) : ℤ) ≤ c i := by omega
  have hci_lt : c i < 2 * (R : ℤ) := sortedColHeight_lt hR1 a b i
  have hj1_lt : j + 1 < 2 * R := by omega
  have hj_lt : j < 2 * R := by omega
  have hin : (sortedDist a i) ^ 2 + (sortedDist b (j + 1)) ^ 2 ≤ (R : ℝ) ^ 2 :=
    (le_sortedColHeight_iff hab.1 hab.2 hj1_lt).1 hj1_le_ci
  have hout : (R : ℝ) ^ 2 < (sortedDist a (i + 1)) ^ 2 + (sortedDist b j) ^ 2 := by
    by_contra! hle
    have hle' : (j : ℤ) ≤ c (i + 1) := (le_sortedColHeight_iff hab.1 hab.2 hj_lt).2 hle
    omega
  -- `j ≥ c_l + 1 ≥ l > i`, so `d = j - i ≥ 1`, and `S = i + j + 1 ≤ m - 1`
  have hj_ge_cl : c (m R / 2) + 1 ≤ (j : ℤ) := by
    have hanti : c (m R / 2) ≤ c (i + 1) := sortedColHeight_antitone (R := R) hab.1 hab.2 hi1_le
    omega
  have hi_lt_j : i < j := by omega
  set d : ℕ := j - i
  have hd_ge1 : 1 ≤ d := by omega
  set S : ℕ := i + j + 1
  have hS_le : S ≤ m R - 1 := by
    have := hdiag_le i (by omega)
    omega
  -- Subtract the two disk inequalities
  set u : ℝ := a - 1 / 4
  set v : ℝ := b - 1 / 4
  set A₁ : ℝ := (-1 : ℝ) ^ (i + 1) * u
  set B₁ : ℝ := (-1 : ℝ) ^ j * v
  have hdiff_id : (sortedDist a (i + 1)) ^ 2 + (sortedDist b j) ^ 2 -
      ((sortedDist a i) ^ 2 + (sortedDist b (j + 1)) ^ 2) =
      ((S : ℝ) + 1) * (A₁ + B₁) - (d : ℝ) * (1 / 2 + A₁ - B₁) := by
    simp only [sortedDist, A₁, B₁, u, v]
    have hS_cast : (S : ℝ) = (i : ℝ) + (j : ℝ) + 1 := by exact_mod_cast (show S = i + j + 1 by rfl)
    have hd_cast : (d : ℝ) = (j : ℝ) - (i : ℝ) := by
      rw [Nat.cast_sub hi_lt_j.le]
    have hpi : (-1 : ℝ) ^ (i + 1) = -((-1 : ℝ) ^ i) := by rw [pow_succ]; ring
    have hpj : (-1 : ℝ) ^ (j + 1) = -((-1 : ℝ) ^ j) := by rw [pow_succ]; ring
    rw [hS_cast, hd_cast, hpi, hpj]
    push_cast
    ring
  have hsub_pos : 0 < ((S : ℝ) + 1) * (A₁ + B₁) - (d : ℝ) * (1 / 2 + A₁ - B₁) := by
    linarith [hin, hout, hdiff_id]
  have hA1_abs : |A₁| = |u| := by
    dsimp only [A₁]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hB1_abs : |B₁| = |v| := by
    dsimp only [B₁]; rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have hfactor_gt : (2 / 5 : ℝ) < 1 / 2 + A₁ - B₁ := by
    have h1 : |A₁ - B₁| ≤ |u| + |v| := by
      calc |A₁ - B₁| ≤ |A₁| + |B₁| := abs_sub _ _
        _ = |u| + |v| := by rw [hA1_abs, hB1_abs]
    linarith [(abs_le.1 h1).1]
  have hd_bound : (d : ℝ) < (5 / 2 : ℝ) * ((S : ℝ) + 1) * |A₁ + B₁| := by
    have h1 : (2 / 5 : ℝ) * (d : ℝ) < (d : ℝ) * (1 / 2 + A₁ - B₁) := by
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_ge1
      nlinarith
    have h2 : ((S : ℝ) + 1) * (A₁ + B₁) ≤ ((S : ℝ) + 1) * |A₁ + B₁| := by
      have hS_pos : 0 ≤ (S : ℝ) + 1 := by positivity
      exact mul_le_mul_of_nonneg_left (le_abs_self _) hS_pos
    linarith
  have hq : 2 * ((sortedDist a (i + 1)) ^ 2 + (sortedDist b j) ^ 2) =
      ((((i + 1 + j : ℕ) : ℝ) + 1) / 2 + A₁ + B₁) ^ 2 +
      ((((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 + A₁ - B₁) ^ 2 :=
    diag_quad a b (i + 1) j
  have hi1j_eq : (i + 1) + j = S := by omega
  have hdiff_ij : (((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 = -((d : ℝ) - 1) / 2 := by
    have hd_cast : (d : ℝ) = (j : ℝ) - (i : ℝ) := by rw [Nat.cast_sub hi_lt_j.le]
    push_cast; linarith
  by_cases hSm : S = m R - 1
  · -- Case `S = m - 1`
    have hpar : Even ((i + 1) + j) ↔ ¬ Even (m R) := by
      rw [hi1j_eq, hSm]
      rcases Nat.even_or_odd (m R) with ⟨t, ht⟩ | ⟨t, ht⟩
      · exact ⟨fun ⟨q, hq⟩ _ => by omega, fun hn => absurd ⟨t, ht⟩ hn⟩
      · exact ⟨fun _ ⟨q, hq⟩ => by omega, fun _ => ⟨t, by omega⟩⟩
    have hs := sign_combo_opp_parity R a b hpar
    have hAB_eq : |A₁ + B₁| = WMinus R a b := by
      dsimp only [A₁, B₁, u, v]
      rw [hs.1, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; rfl
    have hAB_diff : |A₁ - B₁| = WPlus R a b := by
      dsimp only [A₁, B₁, u, v]
      rw [hs.2, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; rfl
    have hS1_eq : (S : ℝ) + 1 = (m R : ℝ) := by
      rw [hSm, Nat.cast_sub (by omega)]; push_cast; ring
    have hm_pos : (0 : ℝ) < (m R : ℝ) := by exact_mod_cast (show 0 < m R by omega)
    have hwm_mul : (m R : ℝ) * WMinus R a b < Real.sqrt (deltaMinus R : ℝ) / 10 := by
      have := (lt_div_iff₀ (by positivity : (0 : ℝ) < 10 * (m R : ℝ))).1 h.2
      linarith
    have hd_lt_dm : (d : ℝ) < Real.sqrt (deltaMinus R : ℝ) / 4 := by
      rw [hS1_eq, hAB_eq] at hd_bound
      linarith
    have hdm_cast : (deltaMinus R : ℝ) = 8 * (R : ℝ) ^ 2 - (m R : ℝ) ^ 2 := by
      rw [deltaMinus, Nat.cast_sub (m_sq_lt R hR1).le]; push_cast; rfl
    have hterm1 : ((((i + 1 + j : ℕ) : ℝ) + 1) / 2 + A₁ + B₁) ^ 2 ≤
        ((m R : ℝ) / 2 + WMinus R a b) ^ 2 := by
      rw [hi1j_eq]
      have h1 : (((S : ℝ) + 1) / 2 + (A₁ + B₁)) = (m R : ℝ) / 2 + (A₁ + B₁) := by linarith only [hS1_eq]
      have h2 := abs_le.1 hAB_eq.le
      have hW_nonneg : 0 ≤ WMinus R a b := abs_nonneg _
      nlinarith only [h1, h2.1, h2.2, hW_nonneg, hm_pos]
    have hterm2 : ((((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 + A₁ - B₁) ^ 2 ≤
        (((d : ℝ) - 1) / 2 + WPlus R a b) ^ 2 := by
      have h1 : |(((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 + (A₁ - B₁)| ≤ ((d : ℝ) - 1) / 2 + WPlus R a b := by
        rw [hdiff_ij]
        have hd1 : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
          have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
          linarith
        calc |-((d : ℝ) - 1) / 2 + (A₁ - B₁)|
            ≤ |-((d : ℝ) - 1) / 2| + |A₁ - B₁| := abs_add_le _ _
          _ = ((d : ℝ) - 1) / 2 + WPlus R a b := by
              rw [show -((d : ℝ) - 1) / 2 = -(((d : ℝ) - 1) / 2) by ring, abs_neg,
                abs_of_nonneg hd1, hAB_diff]
      have hle := abs_le.1 h1
      have hW_nonneg : 0 ≤ WPlus R a b := abs_nonneg _
      have hd1 : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
        linarith
      nlinarith only [hle.1, hle.2, hW_nonneg, hd1]
    have hW1_lt : WPlus R a b < 1 / 14 := by
      rw [← max_WPlus_WMinus R a b] at hsum_abs
      have h14 : 1 / (10 * Real.sqrt (R : ℝ)) < 1 / 14 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsqrtR_ge]
      exact lt_trans (lt_of_le_of_lt (le_max_left _ _) hsum_abs) h14
    have hW2_lt : WMinus R a b < 1 / 14 := by
      rw [← max_WPlus_WMinus R a b] at hsum_abs
      have h14 : 1 / (10 * Real.sqrt (R : ℝ)) < 1 / 14 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsqrtR_ge]
      exact lt_trans (lt_of_le_of_lt (le_max_right _ _) hsum_abs) h14
    have hW1_nonneg : 0 ≤ WPlus R a b := abs_nonneg _
    have hW2_nonneg : 0 ≤ WMinus R a b := abs_nonneg _
    have h4 : (4 : ℝ) ≤ (deltaMinus R : ℝ) := by exact_mod_cast four_le_deltaMinus hR1
    have hsq_dm : Real.sqrt (deltaMinus R : ℝ) ^ 2 = (deltaMinus R : ℝ) :=
      Real.sq_sqrt (Nat.cast_nonneg _)
    have hexp1 : ((m R : ℝ) / 2 + WMinus R a b) ^ 2 =
        (m R : ℝ) ^ 2 / 4 + (m R : ℝ) * WMinus R a b + WMinus R a b ^ 2 := by ring
    by_cases hd1 : d = 1
    · have hterm2' : ((((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 + A₁ - B₁) ^ 2 ≤ WPlus R a b ^ 2 := by
        simpa [hd1] using hterm2
      have hsq2 : Real.sqrt (deltaMinus R : ℝ) ≤ (deltaMinus R : ℝ) / 2 := by
        have h2 : (2 : ℝ) ≤ Real.sqrt (deltaMinus R : ℝ) := by
          rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_le_sqrt h4
        nlinarith only [h2, hsq_dm]
      have hW1_sq : WPlus R a b ^ 2 < 1 / 196 := by nlinarith only [hW1_lt, hW1_nonneg]
      have hW2_sq : WMinus R a b ^ 2 < 1 / 196 := by nlinarith only [hW2_lt, hW2_nonneg]
      linarith only [hq, hout, hterm1, hterm2', hexp1, hdm_cast, hwm_mul, hsq2, h4, hW1_sq, hW2_sq]
    · have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (show 2 ≤ d by omega)
      have hdm_gt8 : (8 : ℝ) < Real.sqrt (deltaMinus R : ℝ) := by linarith only [hd2, hd_lt_dm]
      have hsq8_dm : Real.sqrt (deltaMinus R : ℝ) < (deltaMinus R : ℝ) / 8 := by
        nlinarith only [hdm_gt8, hsq_dm]
      have hW1_dm : WPlus R a b < Real.sqrt (deltaMinus R : ℝ) / 80 := by linarith only [hW1_lt, hdm_gt8]
      have hW2_dm : WMinus R a b < Real.sqrt (deltaMinus R : ℝ) / 80 := by linarith only [hW2_lt, hdm_gt8]
      have hW2_sq : WMinus R a b ^ 2 < (1 / 6400 : ℝ) * (deltaMinus R : ℝ) := by
        nlinarith only [hW2_dm, hW2_nonneg, hsq_dm]
      have hdiff_dm : ((d : ℝ) - 1) / 2 + WPlus R a b < (11 / 80 : ℝ) * Real.sqrt (deltaMinus R : ℝ) := by
        linarith only [hd_lt_dm, hW1_dm]
      have hdiff_nonneg : 0 ≤ ((d : ℝ) - 1) / 2 + WPlus R a b := by linarith only [hd2, hW1_nonneg]
      have hsq_diff : (((d : ℝ) - 1) / 2 + WPlus R a b) ^ 2 <
          (121 / 6400 : ℝ) * (deltaMinus R : ℝ) := by
        nlinarith only [hdiff_dm, hdiff_nonneg, hsq_dm]
      linarith only [hq, hout, hterm1, hterm2, hexp1, hdm_cast, hwm_mul, hsq8_dm, hW2_sq, hsq_diff, h4]
  · -- Case `S ≤ m - 2`
    have hS_le2 : S ≤ m R - 2 := by omega
    have hS1_le : (S : ℝ) + 1 ≤ (m R : ℝ) - 1 := by
      have h1 : (S : ℝ) ≤ ((m R - 2 : ℕ) : ℝ) := by exact_mod_cast hS_le2
      rw [Nat.cast_sub (by omega)] at h1
      push_cast at h1; linarith
    have hAB_le : |A₁ + B₁| < 1 / (10 * Real.sqrt (R : ℝ)) := by
      calc |A₁ + B₁| ≤ |A₁| + |B₁| := abs_add_le _ _
        _ = |u| + |v| := by rw [hA1_abs, hB1_abs]
        _ < 1 / (10 * Real.sqrt (R : ℝ)) := hsum_abs
    have hAB_diff_le : |A₁ - B₁| < 1 / (10 * Real.sqrt (R : ℝ)) := by
      calc |A₁ - B₁| ≤ |A₁| + |B₁| := abs_sub _ _
        _ = |u| + |v| := by rw [hA1_abs, hB1_abs]
        _ < 1 / (10 * Real.sqrt (R : ℝ)) := hsum_abs
    have hd_ub : (d : ℝ) < (m R : ℝ) / (4 * Real.sqrt (R : ℝ)) := by
      have h1 : (5 / 2 : ℝ) * ((S : ℝ) + 1) * |A₁ + B₁| ≤
          (5 / 2 : ℝ) * (m R : ℝ) * (1 / (10 * Real.sqrt (R : ℝ))) := by
        have hm_ge : (S : ℝ) + 1 ≤ (m R : ℝ) := by linarith only [hS1_le]
        have hpos1 : 0 ≤ (S : ℝ) + 1 := by positivity
        nlinarith only [hm_ge, hpos1, hAB_le, abs_nonneg (A₁ + B₁)]
      have h2 : (5 / 2 : ℝ) * (m R : ℝ) * (1 / (10 * Real.sqrt (R : ℝ))) =
          (m R : ℝ) / (4 * Real.sqrt (R : ℝ)) := by ring
      linarith only [hd_bound, h1, h2]
    set g : ℝ := 1 / (10 * Real.sqrt (R : ℝ))
    have hg_pos : 0 < g := by positivity
    have hterm1 : ((((i + 1 + j : ℕ) : ℝ) + 1) / 2 + A₁ + B₁) ^ 2 ≤
        (((m R : ℝ) - 1) / 2 + g) ^ 2 := by
      rw [hi1j_eq]
      have h1 : |((S : ℝ) + 1) / 2 + (A₁ + B₁)| ≤ ((m R : ℝ) - 1) / 2 + g := by
        calc |((S : ℝ) + 1) / 2 + (A₁ + B₁)|
            ≤ |((S : ℝ) + 1) / 2| + |A₁ + B₁| := abs_add_le _ _
          _ = ((S : ℝ) + 1) / 2 + |A₁ + B₁| := by rw [abs_of_nonneg (by positivity)]
          _ ≤ ((m R : ℝ) - 1) / 2 + g := by linarith only [hS1_le, hAB_le]
      have hle := abs_le.1 h1
      have hpos : 0 ≤ ((m R : ℝ) - 1) / 2 + g := by
        have : (5 : ℝ) ≤ (m R : ℝ) := by exact_mod_cast hm5
        linarith only [this, hg_pos]
      nlinarith only [hle.1, hle.2, hpos]
    have hterm2 : ((((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 + A₁ - B₁) ^ 2 ≤
        ((m R : ℝ) / (8 * Real.sqrt (R : ℝ)) + g) ^ 2 := by
      have hd1 : (0 : ℝ) ≤ ((d : ℝ) - 1) / 2 := by
        have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd_ge1
        linarith
      have hd_half : (d : ℝ) / 2 < (m R : ℝ) / (8 * Real.sqrt (R : ℝ)) := by
        rw [show (m R : ℝ) / (8 * Real.sqrt (R : ℝ)) = ((m R : ℝ) / (4 * Real.sqrt (R : ℝ))) / 2 by ring]
        linarith only [hd_ub]
      have h1 : |(((i + 1 : ℕ) : ℝ) - (j : ℝ)) / 2 + (A₁ - B₁)| ≤
          (m R : ℝ) / (8 * Real.sqrt (R : ℝ)) + g := by
        rw [hdiff_ij]
        calc |-((d : ℝ) - 1) / 2 + (A₁ - B₁)|
            ≤ |-((d : ℝ) - 1) / 2| + |A₁ - B₁| := abs_add_le _ _
          _ = ((d : ℝ) - 1) / 2 + |A₁ - B₁| := by
              rw [show -((d : ℝ) - 1) / 2 = -(((d : ℝ) - 1) / 2) by ring, abs_neg,
                abs_of_nonneg hd1]
          _ ≤ (m R : ℝ) / (8 * Real.sqrt (R : ℝ)) + g := by linarith only [hd_half, hAB_diff_le]
      have hle := abs_le.1 h1
      have hpos : 0 ≤ (m R : ℝ) / (8 * Real.sqrt (R : ℝ)) + g := by positivity
      nlinarith only [hle.1, hle.2, hpos]
    -- Show `(((m - 1)/2 + g)² + (m/(8√R) + g)² - 2R²) < 0`
    have hsq8 := sqrt_eight_inner_bounds
    have hm_le : (m R : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := m_le_sqrt_eight_mul R
    have hm_gt : Real.sqrt 8 * (R : ℝ) - 1 < (m R : ℝ) := by
      linarith [sqrt_eight_mul_lt_m_add_one R]
    have h4 : (4 : ℝ) ≤ (deltaMinus R : ℝ) := by exact_mod_cast four_le_deltaMinus hR1
    have hdm_cast : (deltaMinus R : ℝ) = 8 * (R : ℝ) ^ 2 - (m R : ℝ) ^ 2 := by
      rw [deltaMinus, Nat.cast_sub (m_sq_lt R hR1).le]; push_cast; rfl
    have hm_sq_4 : (m R : ℝ) ^ 2 / 4 - 2 * (R : ℝ) ^ 2 ≤ -1 := by linarith only [h4, hdm_cast]
    have hsqR_sq : Real.sqrt (R : ℝ) ^ 2 = (R : ℝ) := Real.sq_sqrt hR_pos.le
    have hR2_real : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have hterm2_sq : ((m R : ℝ) / (8 * Real.sqrt (R : ℝ)) + g) ^ 2 =
        (m R : ℝ) ^ 2 / (64 * (R : ℝ)) + (m R : ℝ) / (40 * (R : ℝ)) + 1 / (100 * (R : ℝ)) := by
      dsimp only [g]
      field_simp [hsqrtR_pos.ne', hR_pos.ne']
      nlinarith only [hsqR_sq]
    have hm2_64R : (m R : ℝ) ^ 2 / (64 * (R : ℝ)) ≤ (R : ℝ) / 8 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have hsq8_eq : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have hm_nn : (0 : ℝ) ≤ (m R : ℝ) := Nat.cast_nonneg _
      nlinarith only [hm_le, hm_nn, hsq8_eq]
    have hm_40R : (m R : ℝ) / (40 * (R : ℝ)) < 1 / 10 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith only [hm_le, hsq8.2, hR_pos]
    have h1_100R : 1 / (100 * (R : ℝ)) ≤ 1 / 200 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hR2_real]
    have hm_g : ((m R : ℝ) - 1) * g < (283 / 1000 : ℝ) * Real.sqrt (R : ℝ) := by
      dsimp only [g]
      have h1 : ((m R : ℝ) - 1) * (1 / (10 * Real.sqrt (R : ℝ))) =
          ((m R : ℝ) - 1) / (10 * Real.sqrt (R : ℝ)) := by ring
      rw [h1, div_lt_iff₀ (by positivity)]
      nlinarith only [hm_le, hsq8.2, hR_pos, hsqR_sq]
    have hg_sq : g ^ 2 ≤ 1 / 200 := by
      dsimp only [g]
      rw [div_pow, one_pow, mul_pow, hsqR_sq]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith only [hR2_real]
    have hneg_R : -((m R : ℝ) / 2) + (R : ℝ) / 8 + (283 / 1000 : ℝ) * Real.sqrt (R : ℝ) <
        -(1 / 2 : ℝ) := by
      have hsqrt_le : Real.sqrt (R : ℝ) ≤ (R : ℝ) / 2 + 1 / 2 := by
        nlinarith only [sq_nonneg (Real.sqrt (R : ℝ) - 1), hsqR_sq]
      nlinarith only [hsqrt_le, hm_gt, hsq8.1, hR2_real]
    have hexp1 : (((m R : ℝ) - 1) / 2 + g) ^ 2 =
        (m R : ℝ) ^ 2 / 4 - (m R : ℝ) / 2 + 1 / 4 + ((m R : ℝ) - 1) * g + g ^ 2 := by ring
    linarith only [hq, hout, hterm1, hterm2, hexp1, hterm2_sq, hm_sq_4, hm2_64R, hm_40R,
      h1_100R, hm_g, hg_sq, hneg_R]

/-! ### `thm:max-inner`: Inclusion `𝓡_R ⊆ 𝓜_R ∩ (0, 1/2)²` and area/diameter lower bounds -/

/-- `thm:max-inner`, inclusion part: `𝓡_R ⊆ 𝓜_R ∩ (0, 1/2)²` for every integer `R ≥ 1`. -/
theorem innerRect_subset_maxSet {R : ℕ} (hR : 1 ≤ R) :
    innerRect R ⊆ maxSet R ∩ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) := by
  intro ⟨a, b⟩ h
  have hop := innerRect_mem_openSquare hR h
  have hab : (a, b) ∈ Omega := innerRect_sub_omega hR h
  refine ⟨?_, hop⟩
  by_cases hR1 : R = 1
  · subst hR1
    refine ⟨hab, ?_⟩
    have hm2 := m_eq_two_at_one
    have hdm : deltaMinus 1 = 4 := by unfold deltaMinus; rw [hm2]; norm_num
    have hdp : deltaPlus 1 = 1 := by unfold deltaPlus; rw [hm2]; norm_num
    have hwp : |a - 1 / 4 + (b - 1 / 4)| < 1 / 12 := by
      have h1 : WPlus 1 a b < innerA 1 := h.1
      have hA : innerA 1 ≤ 1 / 12 := by
        unfold innerA; rw [hm2, hdp]; exact le_trans (min_le_right _ _) (by norm_num)
      unfold WPlus wPlus at h1
      rw [hm2, if_pos ⟨1, rfl⟩] at h1
      linarith
    have hwm : |a - 1 / 4 - (b - 1 / 4)| < 1 / 10 := by
      have h1 : WMinus 1 a b < innerB 1 := h.2
      have hB : innerB 1 = 1 / 10 := by unfold innerB; rw [hm2, hdm]; norm_num
      unfold WMinus wMinus at h1
      rw [hm2, if_pos ⟨1, rfl⟩] at h1
      linarith
    have ha_bd : 1 / 10 < a ∧ a < 4 / 10 := by
      have h1 := abs_lt.1 hwp; have h2 := abs_lt.1 hwm; constructor <;> linarith
    have hb_bd : 1 / 10 < b ∧ b < 4 / 10 := by
      have h1 := abs_lt.1 hwp; have h2 := abs_lt.1 hwm; constructor <;> linarith
    have hc0 : sortedColHeight 1 a b 0 = 1 := by
      have hle : sortedColHeight 1 a b 0 < 2 := sortedColHeight_lt le_rfl a b 0
      have hge : (1 : ℤ) ≤ sortedColHeight 1 a b 0 := by
        rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl,
          le_sortedColHeight_iff hab.1 hab.2 (by omega)]
        rw [show (0 : ℕ) = 2 * 0 from rfl, sortedDist_even,
          show (1 : ℕ) = 2 * 0 + 1 from rfl, sortedDist_odd]
        norm_num; nlinarith
      omega
    have hc1 : sortedColHeight 1 a b 1 = 0 := by
      have hge : (0 : ℤ) ≤ sortedColHeight 1 a b 1 := by
        rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
          le_sortedColHeight_iff hab.1 hab.2 (by omega)]
        rw [show (0 : ℕ) = 2 * 0 from rfl, sortedDist_even,
          show (1 : ℕ) = 2 * 0 + 1 from rfl, sortedDist_odd]
        norm_num; nlinarith
      have hlt : sortedColHeight 1 a b 1 < 1 := by
        by_contra! h1
        have hin := (le_sortedColHeight_iff hab.1 hab.2 (by omega : 1 < 2 * 1)).1 h1
        rw [show (1 : ℕ) = 2 * 0 + 1 from rfl, sortedDist_odd, sortedDist_odd] at hin
        have h1' := abs_lt.1 hwp
        norm_num at hin
        nlinarith [sq_nonneg ((1 - a) - (1 - b))]
      omega
    have hid := deficit_identity_corners le_rfl hab (k := 0) (by omega) (by omega)
    rw [show 2 * 1 - 1 = 1 by rfl, hc0, hc1] at hid
    simp only [Finset.range_zero, Finset.sum_empty] at hid
    have hIco : Finset.Ico 0 1 = {0} := by decide
    rw [hIco, Finset.sum_singleton, hc0, hc1] at hid
    norm_num at hid
    dsimp only
    rw [Nat.cast_one, hm2]
    omega
  · have hR2 : 2 ≤ R := by omega
    rw [mem_maxSet_iff_deficit hR2 hab]
    have hm5 := m_ge_five hR2
    have hm_lt := m_lt_three_mul hR
    set l : ℕ := m R / 2
    have hatt := innerRect_attains_half hR2 h
    have hdiag_le := innerRect_no_diag_m hR2 h
    have hdrop := innerRect_no_double_drop hR2 h
    have hsum_abs := innerRect_abs_sum_lt hR2 h
    have hsqrtR : (14 / 10 : ℝ) < Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 14 / 10)]
      apply Real.sqrt_lt_sqrt (by norm_num)
      have : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
      linarith
    have hab_16 : 1 / 6 < a ∧ a < 1 / 3 ∧ 1 / 6 < b ∧ b < 1 / 3 := by
      have h14 : |a - 1 / 4| + |b - 1 / 4| < 1 / 14 := by
        have : 1 / (10 * Real.sqrt (R : ℝ)) < 1 / 14 := by
          rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
        linarith
      have ha' := abs_lt.1 (show |a - 1 / 4| < 1 / 14 by linarith [abs_nonneg (b - 1 / 4)])
      have hb' := abs_lt.1 (show |b - 1 / 4| < 1 / 14 by linarith [abs_nonneg (a - 1 / 4)])
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    -- Check (i): `c_0 = 2R - 1` and `c_{2R-1} ≥ 0`
    have hc0 : sortedColHeight R a b 0 = 2 * (R : ℤ) - 1 := by
      have hlt := sortedColHeight_lt hR a b 0
      have hge : ((2 * R - 1 : ℕ) : ℤ) ≤ sortedColHeight R a b 0 := by
        rw [le_sortedColHeight_iff hab.1 hab.2 (by omega)]
        rw [show (0 : ℕ) = 2 * 0 from rfl, sortedDist_even,
          show 2 * R - 1 = 2 * (R - 1) + 1 from by omega, sortedDist_odd]
        have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
        have hR2' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
        rw [hcast]; simp only [Nat.cast_zero, zero_add]
        nlinarith
      omega
    have hc_end : 0 ≤ sortedColHeight R a b (2 * R - 1) := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
        le_sortedColHeight_iff hab.1 hab.2 (by omega)]
      rw [show (0 : ℕ) = 2 * 0 from rfl, sortedDist_even,
        show 2 * R - 1 = 2 * (R - 1) + 1 from by omega, sortedDist_odd]
      have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
      have hR2' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
      rw [hcast]; simp only [Nat.cast_zero, zero_add]
      nlinarith
    -- Check (iii) second part: no repeat from `l` onward, via transpose
    have hrep : ∀ i, l ≤ i → i ≤ 2 * R - 2 →
        1 ≤ sortedColHeight R a b i - sortedColHeight R a b (i + 1) := by
      intro i hli hi2
      have hge : sortedColHeight R a b (i + 1) ≤ sortedColHeight R a b i :=
        sortedColHeight_antitone (R := R) hab.1 hab.2 (Nat.le_succ i)
      by_contra! hlt
      have heq : sortedColHeight R a b i = sortedColHeight R a b (i + 1) := by omega
      have hci_nonneg : 0 ≤ sortedColHeight R a b i :=
        le_trans hc_end (sortedColHeight_antitone (R := R) hab.1 hab.2 (by omega))
      set j0 : ℕ := (sortedColHeight R a b i).toNat
      have hj0_cast : (j0 : ℤ) = sortedColHeight R a b i := by omega
      have hi_gt_l : l < i := by
        by_contra! hle
        have hil : i = m R / 2 := by omega
        have hdiag1 := hdiag_le (m R / 2 + 1) (by omega)
        rw [hil] at heq
        omega
      have hj0_lt_l : j0 < l := by
        have h1 := hdiag_le (l + 1) (by omega)
        have h2 : sortedColHeight R a b i ≤ sortedColHeight R a b (l + 1) :=
          sortedColHeight_antitone (R := R) hab.1 hab.2 (show l + 1 ≤ i by omega)
        omega
      have hj01_lt : j0 + 1 < 2 * R := by omega
      have hj0_lt : j0 < 2 * R := by omega
      have hin : (sortedDist b j0) ^ 2 + (sortedDist a (i + 1)) ^ 2 ≤ (R : ℝ) ^ 2 := by
        have h1 : (j0 : ℤ) ≤ sortedColHeight R a b (i + 1) := by omega
        have h2 := (le_sortedColHeight_iff hab.1 hab.2 hj0_lt).1 h1
        linarith
      have hout : (R : ℝ) ^ 2 < (sortedDist b (j0 + 1)) ^ 2 + (sortedDist a i) ^ 2 := by
        by_contra! hle
        have h1 : ((j0 + 1 : ℕ) : ℤ) ≤ sortedColHeight R a b i :=
          (le_sortedColHeight_iff hab.1 hab.2 hj01_lt).2 (by linarith)
        omega
      have hr0 : ((i + 1 : ℕ) : ℤ) ≤ sortedColHeight R b a j0 :=
        (le_sortedColHeight_iff hab.2 hab.1 (by omega)).2 hin
      have hr1 : sortedColHeight R b a (j0 + 1) < (i : ℤ) := by
        by_contra! hle
        have := (le_sortedColHeight_iff hab.2 hab.1 (by omega)).1 hle
        linarith
      have hdrop_swap := innerRect_no_double_drop hR2 (mem_innerRect_swap h) j0 hj0_lt_l
      omega
    exact ⟨m R / 2, by simp [l], by omega, ⟨hc0, hc_end⟩, ⟨hdiag_le, hatt.1⟩, ⟨hdrop, hrep⟩⟩

/-- `thm:max-inner`, area and diameter lower bounds:
`area(𝓜_R) ≥ area(𝓡_R) > 0.016 √(θ_R / R) min(R^(-1/2), 1 - θ_R)` and
`diam(𝓜_R) ≥ diam(𝓡_R) > 0.08 / √R`. -/
theorem max_inner_bounds {R : ℕ} (hR : 1 ≤ R) :
    (volume : Measure (ℝ × ℝ)).real (maxSet R) ≥ (volume : Measure (ℝ × ℝ)).real (innerRect R) ∧
    (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) <
      (volume : Measure (ℝ × ℝ)).real (innerRect R) ∧
    euclidDiam (maxSet R) ≥ euclidDiam (innerRect R) ∧
    (8 / 100 : ℝ) / Real.sqrt (R : ℝ) < euclidDiam (innerRect R) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  have hsub : innerRect R ⊆ maxSet R := fun p hp => (innerRect_subset_maxSet hR hp).1
  have hA_pos := innerA_pos hR
  have hB_pos := innerB_pos hR
  have harea_ge : (volume : Measure (ℝ × ℝ)).real (maxSet R) ≥
      (volume : Measure (ℝ × ℝ)).real (innerRect R) := by
    have hfin : (volume : Measure (ℝ × ℝ)) (maxSet R) ≠ ⊤ := by
      have hsub_om : maxSet R ⊆ Omega := fun _ hp => hp.1
      have hom_fin : (volume : Measure (ℝ × ℝ)) Omega < ⊤ := by
        unfold Omega
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
      exact (lt_of_le_of_lt (measure_mono hsub_om) hom_fin).ne
    exact measureReal_mono hsub hfin
  have hne : (innerRect R).Nonempty := by
    refine ⟨(1 / 4, 1 / 4), ?_, ?_⟩
    · simp only [WPlus, wPlus, sub_self, add_zero, ite_self, abs_zero]; exact hA_pos
    · simp only [WMinus, wMinus, sub_self, add_zero, ite_self, abs_zero]; exact hB_pos
  have hbdd : ∃ M : ℝ, ∀ p ∈ maxSet R, ∀ q ∈ maxSet R, euclidDist p q ≤ M := by
    refine ⟨1, fun p hp q hq => ?_⟩
    unfold euclidDist
    have h1 : (p.1 - q.1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [hp.1.1.1, hp.1.1.2, hq.1.1.1, hq.1.1.2]
    have h2 : (p.2 - q.2) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      nlinarith [hp.1.2.1, hp.1.2.2, hq.1.2.1, hq.1.2.2]
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hdiam_ge : euclidDiam (maxSet R) ≥ euclidDiam (innerRect R) :=
    euclidDiam_mono hsub hne hbdd
  have hvol_eq : (volume : Measure (ℝ × ℝ)).real (innerRect R) = 2 * innerA R * innerB R :=
    volume_real_rotRect R hA_pos.le hB_pos.le
  have hdiam_eq : euclidDiam (innerRect R) = Real.sqrt (2 * ((innerA R) ^ 2 + (innerB R) ^ 2)) :=
    euclidDiam_rotRect R hA_pos hB_pos
  have hrpow : (R : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (R : ℝ) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
      ← Real.sqrt_eq_rpow, one_div]
  refine ⟨harea_ge, ?_, hdiam_ge, ?_⟩
  · -- Area lower bound
    rw [hvol_eq, hrpow]
    by_cases hR1 : R = 1
    · subst hR1
      have hm2 := m_eq_two_at_one
      have hdm : deltaMinus 1 = 4 := by unfold deltaMinus; rw [hm2]; norm_num
      have hdp : deltaPlus 1 = 1 := by unfold deltaPlus; rw [hm2]; norm_num
      have hA_eq : innerA 1 = 1 / 12 := by
        unfold innerA; rw [hm2, hdp]; norm_num
      have hB_eq : innerB 1 = 1 / 10 := by
        unfold innerB; rw [hm2, hdm]; norm_num
      rw [hA_eq, hB_eq]
      have hθ_lt : theta 1 < 1 := theta_lt_one 1
      have hθ_pos : 0 < theta 1 := theta_pos le_rfl
      have h1θ_lt : 1 - theta 1 < 1 / 5 := by
        unfold theta; rw [hm2]; push_cast; linarith [sqrt_eight_inner_bounds.1]
      have hsq_lt : Real.sqrt (theta 1 / (1 : ℝ)) < 1 := by
        rw [div_one, ← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hθ_pos.le hθ_lt
      have hmin_le : min (1 / Real.sqrt (1 : ℝ)) (1 - theta 1) ≤ 1 - theta 1 := min_le_right _ _
      have hsq_nonneg : 0 ≤ Real.sqrt (theta 1 / (1 : ℝ)) := Real.sqrt_nonneg _
      nlinarith
    · have hR2 : 2 ≤ R := by omega
      have hR2' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
      have hsq8 := sqrt_eight_inner_bounds
      have hθ_pos := theta_pos hR
      have h1θ_pos : 0 < 1 - theta R := by linarith [theta_lt_one R]
      have hm_le : (m R : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := m_le_sqrt_eight_mul R
      have hm_gt : Real.sqrt 8 * (R : ℝ) - 1 < (m R : ℝ) := by
        linarith [sqrt_eight_mul_lt_m_add_one R]
      have hm_pos : (0 : ℝ) < (m R : ℝ) := by exact_mod_cast (show 0 < m R by have := m_ge_five hR2; omega)
      -- `B_R > 0.08 √(θ_R / R)`
      have hB_lb : (8 / 100 : ℝ) * Real.sqrt (theta R / (R : ℝ)) < innerB R := by
        unfold innerB
        have hdm_lb : (515 / 100 : ℝ) * (R : ℝ) * theta R < (deltaMinus R : ℝ) := by
          rw [deltaMinus_cast_eq hR]
          have hsum : (515 / 100 : ℝ) * (R : ℝ) < Real.sqrt 8 * (R : ℝ) + (m R : ℝ) := by
            nlinarith only [hsq8.1, hm_gt, hR2']
          nlinarith only [hsum, hθ_pos]
        have hsq : ((8 / 100 : ℝ) * Real.sqrt (theta R / (R : ℝ))) ^ 2 <
            (Real.sqrt (deltaMinus R : ℝ) / (10 * (m R : ℝ))) ^ 2 := by
          conv_lhs => rw [mul_pow, Real.sq_sqrt (div_nonneg hθ_pos.le hR_pos.le)]
          conv_rhs => rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          rw [lt_div_iff₀ (by positivity)]
          have h1 : (m R : ℝ) ^ 2 ≤ 8 * (R : ℝ) ^ 2 := by
            have hsq8_eq : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
            nlinarith only [hm_le, hm_pos, hsq8_eq]
          have h2 : (8 / 100 : ℝ) ^ 2 * (theta R / (R : ℝ)) * (10 ^ 2 * (8 * (R : ℝ) ^ 2)) =
              (512 / 100 : ℝ) * (R : ℝ) * theta R := by
            field_simp [hR_pos.ne']; ring
          have h3 : (8 / 100 : ℝ) ^ 2 * (theta R / (R : ℝ)) * (10 ^ 2 * (m R : ℝ) ^ 2) ≤
              (8 / 100 : ℝ) ^ 2 * (theta R / (R : ℝ)) * (10 ^ 2 * (8 * (R : ℝ) ^ 2)) := by
            have hpos : 0 ≤ (8 / 100 : ℝ) ^ 2 * (theta R / (R : ℝ)) * 10 ^ 2 := by positivity
            nlinarith only [h1, hpos]
          nlinarith only [h2, h3, hdm_lb, hR_pos, hθ_pos]
        nlinarith only [hsq, Real.sqrt_nonneg (theta R / (R : ℝ)), Real.sqrt_nonneg (deltaMinus R : ℝ),
          div_nonneg (Real.sqrt_nonneg (deltaMinus R : ℝ)) (by positivity : (0 : ℝ) ≤ 10 * (m R : ℝ))]
      -- `A_R ≥ 0.1 min(1/√R, 1 - θ_R)`
      have hA_lb : (1 / 10 : ℝ) * min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤ innerA R := by
        unfold innerA
        rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 10)]
        refine min_le_min (by ring_nf; exact le_rfl) ?_
        have hdp_lb : 2 * Real.sqrt 8 * (R : ℝ) * (1 - theta R) < (deltaPlus R : ℝ) := by
          rw [deltaPlus_cast_eq R]
          have := sqrt_eight_mul_lt_m_add_one R
          nlinarith only [this, h1θ_pos]
        have hm1_ub : (m R : ℝ) + 1 < (333 / 100 : ℝ) * (R : ℝ) := by
          nlinarith only [hm_le, hsq8.2, hR2']
        have hlin : (4 / 10 : ℝ) * ((m R : ℝ) + 1) < 2 * Real.sqrt 8 * (R : ℝ) := by
          nlinarith only [hm1_ub, hsq8.1, hR2']
        rw [le_div_iff₀ (by positivity)]
        nlinarith only [hlin, hdp_lb, h1θ_pos]
      have hmin_pos : 0 < min (1 / Real.sqrt (R : ℝ)) (1 - theta R) :=
        lt_min (by positivity) h1θ_pos
      nlinarith only [hA_lb, hB_lb, hmin_pos, Real.sqrt_nonneg (theta R / (R : ℝ))]
  · -- Diameter lower bound
    rw [hdiam_eq]
    by_cases hR1 : R = 1
    · subst hR1
      have hm2 := m_eq_two_at_one
      have hdm : deltaMinus 1 = 4 := by unfold deltaMinus; rw [hm2]; norm_num
      have hdp : deltaPlus 1 = 1 := by unfold deltaPlus; rw [hm2]; norm_num
      have hA_eq : innerA 1 = 1 / 12 := by unfold innerA; rw [hm2, hdp]; norm_num
      have hB_eq : innerB 1 = 1 / 10 := by unfold innerB; rw [hm2, hdm]; norm_num
      rw [hA_eq, hB_eq, Nat.cast_one, Real.sqrt_one, div_one]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 8 / 100)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    · have hR2 : 2 ≤ R := by omega
      have hR2' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
      have hsq8 := sqrt_eight_inner_bounds
      have hθ_pos := theta_pos hR
      have hm_le : (m R : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := m_le_sqrt_eight_mul R
      have hm_gt : Real.sqrt 8 * (R : ℝ) - 1 < (m R : ℝ) := by
        linarith [sqrt_eight_mul_lt_m_add_one R]
      have hm_pos : (0 : ℝ) < (m R : ℝ) := by exact_mod_cast (show 0 < m R by have := m_ge_five hR2; omega)
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (8 / 100 : ℝ) / Real.sqrt (R : ℝ))]
      apply Real.sqrt_lt_sqrt (by positivity)
      rw [div_pow, Real.sq_sqrt hR_pos.le]
      rcases le_or_gt (1 / 2 : ℝ) (theta R) with hθ_ge | hθ_lt
      · -- Use `2 B_R² > (0.08)² / R`
        have hdm_lb : (515 / 100 : ℝ) * (R : ℝ) * theta R < (deltaMinus R : ℝ) := by
          rw [deltaMinus_cast_eq hR]
          have hsum : (515 / 100 : ℝ) * (R : ℝ) < Real.sqrt 8 * (R : ℝ) + (m R : ℝ) := by
            nlinarith only [hsq8.1, hm_gt, hR2']
          nlinarith only [hsum, hθ_pos]
        have hB_sq : (8 / 100 : ℝ) ^ 2 / (R : ℝ) < 2 * (innerB R) ^ 2 := by
          unfold innerB
          conv_rhs => rw [div_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          rw [div_lt_iff₀ hR_pos]
          have h1 : (m R : ℝ) ^ 2 ≤ 8 * (R : ℝ) ^ 2 := by
            have hsq8_eq : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
              rw [mul_pow, Real.sq_sqrt (by norm_num)]
            nlinarith only [hm_le, hm_pos, hsq8_eq]
          have h2 : (2 * ((deltaMinus R : ℝ) / (10 ^ 2 * (m R : ℝ) ^ 2))) * (R : ℝ) =
              2 * (deltaMinus R : ℝ) * (R : ℝ) / (100 * (m R : ℝ) ^ 2) := by ring
          rw [h2, lt_div_iff₀ (by positivity)]
          nlinarith only [h1, hdm_lb, hθ_ge, hR_pos]
        nlinarith only [hB_sq, sq_nonneg (innerA R)]
      · -- Use `2 A_R² = 2 / (100 R) > (0.08)² / R`
        have h1θ_gt : (1 / 2 : ℝ) < 1 - theta R := by linarith
        have hdp_lb : 2 * Real.sqrt 8 * (R : ℝ) * (1 - theta R) < (deltaPlus R : ℝ) := by
          rw [deltaPlus_cast_eq R]
          have := sqrt_eight_mul_lt_m_add_one R
          nlinarith only [this, h1θ_gt]
        have hm1_ub : (m R : ℝ) + 1 < (333 / 100 : ℝ) * (R : ℝ) := by
          nlinarith only [hm_le, hsq8.2, hR2']
        have hA_ge : 1 / (10 * Real.sqrt (R : ℝ)) ≤ (deltaPlus R : ℝ) / (4 * ((m R : ℝ) + 1)) := by
          have hsqrt2 : (1 : ℝ) < Real.sqrt (R : ℝ) := by
            rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by linarith only [hR2'])
          have hleft : 1 / (10 * Real.sqrt (R : ℝ)) < 1 / 10 := by
            rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith only [hsqrt2]
          have hright : (2 / 10 : ℝ) < (deltaPlus R : ℝ) / (4 * ((m R : ℝ) + 1)) := by
            rw [lt_div_iff₀ (by positivity)]
            have hlin : (8 / 10 : ℝ) * ((m R : ℝ) + 1) < Real.sqrt 8 * (R : ℝ) := by
              nlinarith only [hm1_ub, hsq8.1, hR2']
            nlinarith only [hlin, hdp_lb, h1θ_gt, hR_pos]
          linarith only [hleft, hright]
        have hA_eq : innerA R = 1 / (10 * Real.sqrt (R : ℝ)) := min_eq_left hA_ge
        rw [hA_eq]
        have h1 : (8 / 100 : ℝ) ^ 2 / (R : ℝ) < 2 * (1 / (10 * Real.sqrt (R : ℝ))) ^ 2 := by
          conv_rhs => rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hR_pos.le]
          rw [div_lt_iff₀ hR_pos]
          field_simp [hR_pos.ne']
          norm_num
        nlinarith only [h1, sq_nonneg (innerB R)]

end LatticeDisk.Maximisers
