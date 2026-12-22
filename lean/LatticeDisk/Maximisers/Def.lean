import LatticeDisk.Extremes.Sorted
import LatticeDisk.Slope.Def
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Definitions and basic geometry for the maximising set (`sec:maximisers`)

Sets up the notation of Subsection 3.3 of `paper/main.tex`:
- `m R = ⌊√8 R⌋`, `theta R = √8 R - m R = {√8 R}`,
- `deltaMinus R = 8R² - m²`, `deltaPlus R = (m + 1)² - 8R²`,
- Diophantine lower bounds `eq:diophantine-lb`,
- the field-independent maximising set `maxSet R = {(a, b) ∈ Ω : rank_F D_R(a, b) = 4R - m}`,
- parity-aligned diagonal coordinates `(wPlus, wMinus)` and `(WPlus, WMinus)`,
- the diagonal quadratic identity `eq:diag-quad`,
- rotated open rectangles `rotRect R A B`, their Lebesgue area `2 A B`, and Euclidean diameter
  `√(2 (A² + B²))`.
-/

namespace LatticeDisk.Maximisers

open LatticeDisk MeasureTheory

/-- `m = ⌊√8 R⌋`. -/
noncomputable def m (R : ℕ) : ℕ := ⌊Real.sqrt 8 * (R : ℝ)⌋₊

/-- Fractional part `θ_R = √8 R - ⌊√8 R⌋`. -/
noncomputable def theta (R : ℕ) : ℝ := Real.sqrt 8 * (R : ℝ) - (m R : ℝ)

/-- `Δ_- = 8R² - m²`. -/
noncomputable def deltaMinus (R : ℕ) : ℕ := 8 * R ^ 2 - (m R) ^ 2

/-- `Δ_+ = (m + 1)² - 8R²`. -/
noncomputable def deltaPlus (R : ℕ) : ℕ := (m R + 1) ^ 2 - 8 * R ^ 2

/-- The field-independent maximising set `𝓜_R = {(a, b) ∈ Ω : rank_F D_R(a, b) = 4R - m}`. -/
def maxSet (R : ℕ) : Set (ℝ × ℝ) :=
  {p ∈ Omega | (corners (R : ℝ) p.1 p.2).ncard = 4 * R - m R}

lemma mem_maxSet_iff_eRank (F : Type*) [Field F] (R : ℕ) (p : ℝ × ℝ) :
    p ∈ maxSet R ↔ p ∈ Omega ∧ (disk F (R : ℝ) p.1 p.2).eRank = ((4 * R - m R : ℕ) : ℕ∞) := by
  simp only [maxSet, Set.mem_ofPred_eq, eRank_disk, Nat.cast_inj]

lemma mem_maxSet_swap {R : ℕ} {a b : ℝ} (h : (a, b) ∈ maxSet R) : (b, a) ∈ maxSet R := by
  refine ⟨⟨h.1.2, h.1.1⟩, ?_⟩
  rw [ncard_corners_swap]
  exact h.2

/-- Parity-aligned diagonal coordinate `w_+`: `u + v` if `m` is even, `u - v` if `m` is odd,
where `u = a - 1/4`, `v = b - 1/4`. -/
noncomputable def wPlus (R : ℕ) (a b : ℝ) : ℝ :=
  if Even (m R) then (a - 1 / 4) + (b - 1 / 4) else (a - 1 / 4) - (b - 1 / 4)

/-- Parity-aligned diagonal coordinate `w_-`: `u - v` if `m` is even, `u + v` if `m` is odd. -/
noncomputable def wMinus (R : ℕ) (a b : ℝ) : ℝ :=
  if Even (m R) then (a - 1 / 4) - (b - 1 / 4) else (a - 1 / 4) + (b - 1 / 4)

/-- `W_+ = |w_+|`. -/
noncomputable def WPlus (R : ℕ) (a b : ℝ) : ℝ := |wPlus R a b|

/-- `W_- = |w_-|`. -/
noncomputable def WMinus (R : ℕ) (a b : ℝ) : ℝ := |wMinus R a b|

/-- Rotated open rectangle `{(a, b) ∈ ℝ² : W_+ < A, W_- < B}`. -/
def rotRect (R : ℕ) (A B : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | WPlus R p.1 p.2 < A ∧ WMinus R p.1 p.2 < B}

/-- Euclidean diameter of a subset of `ℝ × ℝ`. -/
noncomputable def euclidDiam (S : Set (ℝ × ℝ)) : ℝ :=
  sSup {d : ℝ | ∃ p ∈ S, ∃ q ∈ S, d = euclidDist p q}

/-! ### Basic bounds on `m`, `θ_R`, `Δ_-`, `Δ_+`, and `eq:diophantine-lb` -/

lemma theta_eq_fract (R : ℕ) : theta R = Int.fract (Real.sqrt 8 * (R : ℝ)) := by
  unfold theta m Int.fract
  have hfl : (⌊Real.sqrt 8 * (R : ℝ)⌋ : ℤ) = (⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℤ) := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast Nat.floor_le (by positivity : (0 : ℝ) ≤ Real.sqrt 8 * (R : ℝ)),
      by exact_mod_cast Nat.lt_floor_add_one (Real.sqrt 8 * (R : ℝ))⟩
  rw [hfl]
  simp

lemma m_sq_lt (R : ℕ) (hR : 1 ≤ R) : (m R) ^ 2 < 8 * R ^ 2 :=
  floor_sqrt_eight_sq_lt hR

lemma eight_sq_lt_m_succ_sq (R : ℕ) : 8 * R ^ 2 < (m R + 1) ^ 2 := by
  have h : Real.sqrt 8 * (R : ℝ) < (m R : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < ((m R : ℝ) + 1) ^ 2 := by
    nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R)]
  rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
  exact_mod_cast hsq

lemma four_le_deltaMinus {R : ℕ} (hR : 1 ≤ R) : 4 ≤ deltaMinus R := by
  have h := eight_mul_sq_sub_floor_sq_ge_four hR
  unfold deltaMinus m at *
  omega

lemma seven_le_deltaMinus_of_odd {R : ℕ} (hR : 1 ≤ R) (hodd : Odd (m R)) :
    7 ≤ deltaMinus R := by
  have hm : m R % 2 = 1 := by rcases hodd with ⟨k, hk⟩; omega
  have h := eight_mul_sq_sub_odd_sq_ge_seven hm (m_sq_lt R hR)
  unfold deltaMinus
  omega

lemma one_le_deltaPlus (R : ℕ) : 1 ≤ deltaPlus R := by
  have h := eight_sq_lt_m_succ_sq R
  unfold deltaPlus
  omega

lemma four_le_deltaPlus_of_odd {R : ℕ} (hodd : Odd (m R)) : 4 ≤ deltaPlus R := by
  have hlt := eight_sq_lt_m_succ_sq R
  rcases hodd with ⟨k, hk⟩
  have hmod : (m R + 1) ^ 2 % 4 = 0 := by rw [hk]; ring_nf; omega
  have h8 : (8 * R ^ 2) % 4 = 0 := by omega
  unfold deltaPlus
  omega

lemma m_ge_two {R : ℕ} (hR : 1 ≤ R) : 2 ≤ m R := by
  apply Nat.le_floor
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have h8 : (2 : ℝ) ≤ Real.sqrt 8 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  push_cast; nlinarith

lemma m_ge_five {R : ℕ} (hR : 2 ≤ R) : 5 ≤ m R := by
  apply Nat.le_floor
  have hR' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hsq : (5 : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]; nlinarith
  push_cast
  nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R)]

lemma two_mul_le_m (R : ℕ) : 2 * R ≤ m R := by
  apply Nat.le_floor
  have h8 : (2 : ℝ) ≤ Real.sqrt 8 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
    exact Real.sqrt_le_sqrt (by norm_num)
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) R]

lemma m_lt_three_mul {R : ℕ} (hR : 1 ≤ R) : m R < 3 * R :=
  floor_sqrt_eight_mul_lt_three_mul hR

lemma m_le_sqrt_eight_mul (R : ℕ) : (m R : ℝ) ≤ Real.sqrt 8 * (R : ℝ) :=
  Nat.floor_le (by positivity)

lemma sqrt_eight_mul_lt_m_add_one (R : ℕ) : Real.sqrt 8 * (R : ℝ) < (m R : ℝ) + 1 :=
  Nat.lt_floor_add_one _

lemma theta_pos {R : ℕ} (hR : 1 ≤ R) : 0 < theta R := by
  unfold theta
  have hlt := m_sq_lt R hR
  have hlt' : (m R : ℝ) ^ 2 < (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact_mod_cast hlt
  have hle : (m R : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := m_le_sqrt_eight_mul R
  have hne : (m R : ℝ) ≠ Real.sqrt 8 * (R : ℝ) := by
    intro heq; rw [heq] at hlt'; exact lt_irrefl _ hlt'
  linarith [lt_of_le_of_ne hle hne]

lemma theta_lt_one (R : ℕ) : theta R < 1 := by
  unfold theta
  linarith [sqrt_eight_mul_lt_m_add_one R]

lemma deltaMinus_cast_eq {R : ℕ} (hR : 1 ≤ R) :
    (deltaMinus R : ℝ) = theta R * (Real.sqrt 8 * (R : ℝ) + (m R : ℝ)) := by
  have hle : (m R) ^ 2 ≤ 8 * R ^ 2 := (m_sq_lt R hR).le
  rw [deltaMinus, Nat.cast_sub hle]
  push_cast
  unfold theta
  have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

lemma deltaPlus_cast_eq (R : ℕ) :
    (deltaPlus R : ℝ) = (1 - theta R) * ((m R : ℝ) + 1 + Real.sqrt 8 * (R : ℝ)) := by
  have hle : 8 * R ^ 2 ≤ (m R + 1) ^ 2 := (eight_sq_lt_m_succ_sq R).le
  rw [deltaPlus, Nat.cast_sub hle]
  push_cast
  unfold theta
  have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith

/-- First inequality of `eq:diophantine-lb`: `θ_R > 1 / (√2 R)`. -/
theorem diophantine_lb_theta {R : ℕ} (hR : 1 ≤ R) :
    1 / (Real.sqrt 2 * (R : ℝ)) < theta R := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have h4 : (4 : ℝ) ≤ (deltaMinus R : ℝ) := by exact_mod_cast four_le_deltaMinus hR
  have hfac := deltaMinus_cast_eq hR
  have hm_lt : (m R : ℝ) < Real.sqrt 8 * (R : ℝ) := by
    have := theta_pos hR; unfold theta at this; linarith
  have hsum_lt : Real.sqrt 8 * (R : ℝ) + (m R : ℝ) < 4 * Real.sqrt 2 * (R : ℝ) := by
    rw [sqrt_eight_eq] at hm_lt ⊢; linarith
  have hθ_pos := theta_pos hR
  have hmul : (4 : ℝ) < theta R * (4 * Real.sqrt 2 * (R : ℝ)) := by nlinarith
  have hden : 0 < Real.sqrt 2 * (R : ℝ) := by positivity
  rw [div_lt_iff₀ hden]
  linarith

/-- Second inequality of `eq:diophantine-lb`: `1 - θ_R > 1 / (4√2 R + 1)`. -/
theorem diophantine_lb_one_sub_theta {R : ℕ} (hR : 1 ≤ R) :
    1 / (4 * Real.sqrt 2 * (R : ℝ) + 1) < 1 - theta R := by
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have h1 : (1 : ℝ) ≤ (deltaPlus R : ℝ) := by exact_mod_cast one_le_deltaPlus R
  have hfac := deltaPlus_cast_eq R
  have hm_lt : (m R : ℝ) < Real.sqrt 8 * (R : ℝ) := by
    have := theta_pos hR; unfold theta at this; linarith
  have hsum_lt : (m R : ℝ) + 1 + Real.sqrt 8 * (R : ℝ) < 4 * Real.sqrt 2 * (R : ℝ) + 1 := by
    rw [sqrt_eight_eq] at hm_lt ⊢; linarith
  have h1θ_pos : 0 < 1 - theta R := by linarith [theta_lt_one R]
  have hmul : (1 : ℝ) < (1 - theta R) * (4 * Real.sqrt 2 * (R : ℝ) + 1) := by nlinarith
  have hden : 0 < 4 * Real.sqrt 2 * (R : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hden]
  linarith

/-! ### Diagonal coordinate identities and `eq:diag-quad` -/

lemma max_abs_add_sub (u v : ℝ) : max |u + v| |u - v| = |u| + |v| := by
  apply le_antisymm
  · exact max_le (abs_add_le u v) (abs_sub u v)
  · rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
    · calc |u| + |v| = |u + v| := by
            rw [abs_of_nonneg hu, abs_of_nonneg hv, abs_of_nonneg (by linarith)]
        _ ≤ max |u + v| |u - v| := le_max_left _ _
    · calc |u| + |v| = |u - v| := by
            rw [abs_of_nonneg hu, abs_of_neg hv, abs_of_nonneg (by linarith)]; ring
        _ ≤ max |u + v| |u - v| := le_max_right _ _
    · calc |u| + |v| = |u - v| := by
            rw [abs_of_neg hu, abs_of_nonneg hv, abs_of_nonpos (by linarith)]; ring
        _ ≤ max |u + v| |u - v| := le_max_right _ _
    · calc |u| + |v| = |u + v| := by
            rw [abs_of_neg hu, abs_of_neg hv, abs_of_nonpos (by linarith)]; ring
        _ ≤ max |u + v| |u - v| := le_max_left _ _

lemma max_WPlus_WMinus (R : ℕ) (a b : ℝ) :
    max (WPlus R a b) (WMinus R a b) = |a - 1 / 4| + |b - 1 / 4| := by
  unfold WPlus WMinus wPlus wMinus
  split_ifs
  · exact max_abs_add_sub _ _
  · rw [max_comm]; exact max_abs_add_sub _ _

lemma sq_add_sq_eq_W (R : ℕ) (a b : ℝ) :
    (a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2 = (WPlus R a b ^ 2 + WMinus R a b ^ 2) / 2 := by
  unfold WPlus WMinus wPlus wMinus
  split_ifs <;> simp only [sq_abs] <;> ring

lemma WPlus_swap (R : ℕ) (a b : ℝ) : WPlus R b a = WPlus R a b := by
  unfold WPlus wPlus
  split_ifs
  · rw [add_comm]
  · rw [abs_sub_comm]

lemma WMinus_swap (R : ℕ) (a b : ℝ) : WMinus R b a = WMinus R a b := by
  unfold WMinus wMinus
  split_ifs
  · rw [abs_sub_comm]
  · rw [add_comm]

lemma abs_sub_quarter_le_of_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    |a - 1 / 4| ≤ 1 / 4 :=
  abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩

lemma WPlus_le_half {R : ℕ} {a b : ℝ} (hab : (a, b) ∈ Omega) : WPlus R a b ≤ 1 / 2 := by
  have h := max_WPlus_WMinus R a b
  have h1 := abs_sub_quarter_le_of_mem_Icc hab.1
  have h2 := abs_sub_quarter_le_of_mem_Icc hab.2
  linarith [le_max_left (WPlus R a b) (WMinus R a b)]

lemma WMinus_le_half {R : ℕ} {a b : ℝ} (hab : (a, b) ∈ Omega) : WMinus R a b ≤ 1 / 2 := by
  have h := max_WPlus_WMinus R a b
  have h1 := abs_sub_quarter_le_of_mem_Icc hab.1
  have h2 := abs_sub_quarter_le_of_mem_Icc hab.2
  linarith [le_max_right (WPlus R a b) (WMinus R a b)]

/-- `eq:diag-quad`: on any diagonal `i + j = S`,
`2(x_i² + y_j²) = ((S + 1)/2 + (-1)^i u + (-1)^j v)² + ((i - j)/2 + (-1)^i u - (-1)^j v)²`. -/
theorem diag_quad (a b : ℝ) (i j : ℕ) :
    2 * ((sortedDist a i) ^ 2 + (sortedDist b j) ^ 2) =
      ((((i + j : ℕ) : ℝ) + 1) / 2 + (-1 : ℝ) ^ i * (a - 1 / 4) + (-1 : ℝ) ^ j * (b - 1 / 4)) ^ 2 +
      (((i : ℝ) - (j : ℝ)) / 2 + (-1 : ℝ) ^ i * (a - 1 / 4) - (-1 : ℝ) ^ j * (b - 1 / 4)) ^ 2 := by
  simp only [sortedDist]
  push_cast
  ring

lemma neg_one_pow_eq_of_even_add {i j : ℕ} (h : Even (i + j)) :
    (-1 : ℝ) ^ j = (-1 : ℝ) ^ i := by
  rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj | hj
  · rw [hi.neg_one_pow, hj.neg_one_pow]
  · exfalso; rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; rcases h with ⟨c, hc⟩; omega
  · exfalso; rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; rcases h with ⟨c, hc⟩; omega
  · rw [hi.neg_one_pow, hj.neg_one_pow]

lemma neg_one_pow_eq_neg_of_odd_add {i j : ℕ} (h : Odd (i + j)) :
    (-1 : ℝ) ^ j = -((-1 : ℝ) ^ i) := by
  rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj | hj
  · exfalso; rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; rcases h with ⟨c, hc⟩; omega
  · rw [hi.neg_one_pow, hj.neg_one_pow]
  · rw [hi.neg_one_pow, hj.neg_one_pow]; norm_num
  · exfalso; rcases hi with ⟨a, rfl⟩; rcases hj with ⟨b, rfl⟩; rcases h with ⟨c, hc⟩; omega

lemma sign_combo_same_parity (R : ℕ) (a b : ℝ) {i j : ℕ} (hpar : Even (i + j) ↔ Even (m R)) :
    (-1 : ℝ) ^ i * (a - 1 / 4) + (-1 : ℝ) ^ j * (b - 1 / 4) = (-1 : ℝ) ^ i * wPlus R a b ∧
    (-1 : ℝ) ^ i * (a - 1 / 4) - (-1 : ℝ) ^ j * (b - 1 / 4) = (-1 : ℝ) ^ i * wMinus R a b := by
  unfold wPlus wMinus
  by_cases hm : Even (m R)
  · rw [if_pos hm, if_pos hm, neg_one_pow_eq_of_even_add (hpar.mpr hm)]
    constructor <;> ring
  · have hodd : Odd (i + j) := Nat.not_even_iff_odd.1 (mt hpar.mp hm)
    rw [if_neg hm, if_neg hm, neg_one_pow_eq_neg_of_odd_add hodd]
    constructor <;> ring

lemma sign_combo_opp_parity (R : ℕ) (a b : ℝ) {i j : ℕ} (hpar : Even (i + j) ↔ ¬ Even (m R)) :
    (-1 : ℝ) ^ i * (a - 1 / 4) + (-1 : ℝ) ^ j * (b - 1 / 4) = (-1 : ℝ) ^ i * wMinus R a b ∧
    (-1 : ℝ) ^ i * (a - 1 / 4) - (-1 : ℝ) ^ j * (b - 1 / 4) = (-1 : ℝ) ^ i * wPlus R a b := by
  unfold wPlus wMinus
  by_cases hm : Even (m R)
  · have hodd : Odd (i + j) := Nat.not_even_iff_odd.1 (fun hev => hpar.mp hev hm)
    rw [if_pos hm, if_pos hm, neg_one_pow_eq_neg_of_odd_add hodd]
    constructor <;> ring
  · rw [if_neg hm, if_neg hm, neg_one_pow_eq_of_even_add (hpar.mpr hm)]
    constructor <;> ring

/-! ### Area and Euclidean diameter of `rotRect R A B` -/

private noncomputable def diagLinearEven : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 + p.2, p.1 - p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

private noncomputable def diagLinearOdd : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun p := (p.1 - p.2, p.1 + p.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

private noncomputable def prodEquivFinTwo : (ℝ × ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun p := ![p.1, p.2]
  invFun v := (v 0, v 1)
  left_inv p := by ext <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl

private lemma det_diagLinearEven : LinearMap.det diagLinearEven = -2 := by
  let b := (Pi.basisFun ℝ (Fin 2)).map prodEquivFinTwo.symm
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, prodEquivFinTwo, diagLinearEven, LinearMap.toMatrix_apply]
  norm_num

private lemma det_diagLinearOdd : LinearMap.det diagLinearOdd = 2 := by
  let b := (Pi.basisFun ℝ (Fin 2)).map prodEquivFinTwo.symm
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  simp [b, prodEquivFinTwo, diagLinearOdd, LinearMap.toMatrix_apply]
  norm_num

/-- Lebesgue measure of the rotated open rectangle `W_+ < A, W_- < B` is `2 A B`. -/
theorem volume_rotRect (R : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (volume : Measure (ℝ × ℝ)) (rotRect R A B) = ENNReal.ofReal (2 * A * B) := by
  let box : Set (ℝ × ℝ) := Set.Ioo (-A) A ×ˢ Set.Ioo (-B) B
  have hbox : (volume : Measure (ℝ × ℝ)) box = ENNReal.ofReal (4 * A * B) := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by linarith)]
    congr 1; ring
  let L : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) := if Even (m R) then diagLinearEven else diagLinearOdd
  have hdet_abs : |LinearMap.det L| = 2 := by
    dsimp only [L]
    split_ifs
    · rw [det_diagLinearEven]; norm_num
    · rw [det_diagLinearOdd]; norm_num
  have hdet_ne : LinearMap.det L ≠ 0 := by
    intro h; rw [h, abs_zero] at hdet_abs; norm_num at hdet_abs
  have hset : rotRect R A B = (fun p : ℝ × ℝ => p + (-(1 / 4 : ℝ), -(1 / 4 : ℝ))) ⁻¹' (L ⁻¹' box) := by
    ext ⟨a, b⟩
    simp only [rotRect, Set.mem_ofPred_eq, Set.mem_preimage, box, Set.mem_prod, Set.mem_Ioo,
      WPlus, WMinus, wPlus, wMinus, L, Prod.mk_add_mk]
    by_cases hm : Even (m R)
    · rw [if_pos hm, if_pos hm, if_pos hm]
      simp only [diagLinearEven, LinearMap.coe_mk, AddHom.coe_mk, abs_lt]
      constructor <;> intro h <;>
        exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
               ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
    · rw [if_neg hm, if_neg hm, if_neg hm]
      simp only [diagLinearOdd, LinearMap.coe_mk, AddHom.coe_mk, abs_lt]
      constructor <;> intro h <;>
        exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩,
               ⟨by linarith [h.2.1], by linarith [h.2.2]⟩⟩
  rw [hset, measure_preimage_add_right, Measure.addHaar_preimage_linearMap volume hdet_ne box,
    abs_inv, hdet_abs, hbox, ← ENNReal.ofReal_mul (by positivity)]
  congr 1; ring

lemma volume_real_rotRect (R : ℕ) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) :
    (volume : Measure (ℝ × ℝ)).real (rotRect R A B) = 2 * A * B := by
  rw [Measure.real, volume_rotRect R hA hB, ENNReal.toReal_ofReal (by positivity)]

lemma euclidDist_eq_W_diff (R : ℕ) (p q : ℝ × ℝ) :
    euclidDist p q =
      Real.sqrt (((wPlus R p.1 p.2 - wPlus R q.1 q.2) ^ 2 +
        (wMinus R p.1 p.2 - wMinus R q.1 q.2) ^ 2) / 2) := by
  unfold euclidDist wPlus wMinus
  congr 1
  split_ifs <;> ring

lemma euclidDiam_nonneg {S : Set (ℝ × ℝ)} : 0 ≤ euclidDiam S := by
  unfold euclidDiam
  by_cases hne : ({d : ℝ | ∃ p ∈ S, ∃ q ∈ S, d = euclidDist p q}).Nonempty
  · by_cases hbdd : BddAbove {d : ℝ | ∃ p ∈ S, ∃ q ∈ S, d = euclidDist p q}
    · rcases hne with ⟨d, p, hp, q, hq, rfl⟩
      exact le_trans (euclidDist_nonneg p q) (le_csSup hbdd ⟨p, hp, q, hq, rfl⟩)
    · rw [Real.sSup_of_not_bddAbove hbdd]
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]

lemma euclidDist_le_euclidDiam {S : Set (ℝ × ℝ)}
    (hbdd : ∃ M : ℝ, ∀ p ∈ S, ∀ q ∈ S, euclidDist p q ≤ M)
    {p q : ℝ × ℝ} (hp : p ∈ S) (hq : q ∈ S) :
    euclidDist p q ≤ euclidDiam S := by
  apply le_csSup
  · rcases hbdd with ⟨M, hM⟩
    exact ⟨M, by rintro d ⟨p', hp', q', hq', rfl⟩; exact hM p' hp' q' hq'⟩
  · exact ⟨p, hp, q, hq, rfl⟩

lemma euclidDiam_le {S : Set (ℝ × ℝ)} {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ p ∈ S, ∀ q ∈ S, euclidDist p q ≤ M) :
    euclidDiam S ≤ M := by
  unfold euclidDiam
  by_cases hne : ({d : ℝ | ∃ p ∈ S, ∃ q ∈ S, d = euclidDist p q}).Nonempty
  · refine csSup_le hne ?_
    rintro d ⟨p, hp, q, hq, rfl⟩
    exact hM p hp q hq
  · rw [Set.not_nonempty_iff_eq_empty.1 hne, Real.sSup_empty]
    exact hM0

lemma euclidDiam_mono {S₁ S₂ : Set (ℝ × ℝ)} (hsub : S₁ ⊆ S₂) (hne : S₁.Nonempty)
    (hbdd : ∃ M : ℝ, ∀ p ∈ S₂, ∀ q ∈ S₂, euclidDist p q ≤ M) :
    euclidDiam S₁ ≤ euclidDiam S₂ := by
  unfold euclidDiam
  refine csSup_le_csSup ?_ ?_ ?_
  · rcases hbdd with ⟨M, hM⟩
    exact ⟨M, by rintro d ⟨p, hp, q, hq, rfl⟩; exact hM p hp q hq⟩
  · rcases hne with ⟨p, hp⟩
    exact ⟨euclidDist p p, p, hp, p, hp, rfl⟩
  · rintro d ⟨p, hp, q, hq, rfl⟩
    exact ⟨p, hsub hp, q, hsub hq, rfl⟩

/-- Euclidean diameter of the rotated open rectangle `rotRect R A B` is `√(2(A² + B²))`. -/
theorem euclidDiam_rotRect (R : ℕ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    euclidDiam (rotRect R A B) = Real.sqrt (2 * (A ^ 2 + B ^ 2)) := by
  apply le_antisymm
  · refine euclidDiam_le (Real.sqrt_nonneg _) fun p hp q hq => ?_
    rw [euclidDist_eq_W_diff R p q]
    apply Real.sqrt_le_sqrt
    have hp1 : |wPlus R p.1 p.2| < A := hp.1
    have hq1 : |wPlus R q.1 q.2| < A := hq.1
    have hp2 : |wMinus R p.1 p.2| < B := hp.2
    have hq2 : |wMinus R q.1 q.2| < B := hq.2
    have hd1 : |wPlus R p.1 p.2 - wPlus R q.1 q.2| < 2 * A := by
      calc |wPlus R p.1 p.2 - wPlus R q.1 q.2|
          ≤ |wPlus R p.1 p.2| + |wPlus R q.1 q.2| := abs_sub _ _
        _ < 2 * A := by linarith
    have hd2 : |wMinus R p.1 p.2 - wMinus R q.1 q.2| < 2 * B := by
      calc |wMinus R p.1 p.2 - wMinus R q.1 q.2|
          ≤ |wMinus R p.1 p.2| + |wMinus R q.1 q.2| := abs_sub _ _
        _ < 2 * B := by linarith
    have hs1 : (wPlus R p.1 p.2 - wPlus R q.1 q.2) ^ 2 ≤ (2 * A) ^ 2 := by
      have := abs_le.1 hd1.le; nlinarith
    have hs2 : (wMinus R p.1 p.2 - wMinus R q.1 q.2) ^ 2 ≤ (2 * B) ^ 2 := by
      have := abs_le.1 hd2.le; nlinarith
    nlinarith
  · -- Lower bound: approach the corners `(w_+, w_-) = ±(t A, t B)` for `t ∈ (0, 1)`
    have hbdd : ∃ M : ℝ, ∀ p ∈ rotRect R A B, ∀ q ∈ rotRect R A B, euclidDist p q ≤ M := by
      refine ⟨Real.sqrt (2 * (A ^ 2 + B ^ 2)), fun p hp q hq => ?_⟩
      rw [euclidDist_eq_W_diff R p q]
      apply Real.sqrt_le_sqrt
      have hp1 : |wPlus R p.1 p.2| < A := hp.1
      have hq1 : |wPlus R q.1 q.2| < A := hq.1
      have hp2 : |wMinus R p.1 p.2| < B := hp.2
      have hq2 : |wMinus R q.1 q.2| < B := hq.2
      have h1 : |wPlus R p.1 p.2 - wPlus R q.1 q.2| ≤ 2 * A := by
        linarith [abs_sub (wPlus R p.1 p.2) (wPlus R q.1 q.2)]
      have h2 : |wMinus R p.1 p.2 - wMinus R q.1 q.2| ≤ 2 * B := by
        linarith [abs_sub (wMinus R p.1 p.2) (wMinus R q.1 q.2)]
      have hs1 : (wPlus R p.1 p.2 - wPlus R q.1 q.2) ^ 2 ≤ (2 * A) ^ 2 := by
        have := abs_le.1 h1; nlinarith
      have hs2 : (wMinus R p.1 p.2 - wMinus R q.1 q.2) ^ 2 ≤ (2 * B) ^ 2 := by
        have := abs_le.1 h2; nlinarith
      nlinarith
    have ht_le : ∀ t : ℝ, 0 < t → t < 1 →
        t * Real.sqrt (2 * (A ^ 2 + B ^ 2)) ≤ euclidDiam (rotRect R A B) := by
      intro t ht0 ht1
      let p : ℝ × ℝ :=
        if Even (m R) then (1 / 4 + t * (A + B) / 2, 1 / 4 + t * (A - B) / 2)
        else (1 / 4 + t * (A + B) / 2, 1 / 4 + t * (B - A) / 2)
      let q : ℝ × ℝ :=
        if Even (m R) then (1 / 4 - t * (A + B) / 2, 1 / 4 - t * (A - B) / 2)
        else (1 / 4 - t * (A + B) / 2, 1 / 4 - t * (B - A) / 2)
      have hp_wp : wPlus R p.1 p.2 = t * A := by
        dsimp only [p, wPlus]; split_ifs <;> ring
      have hp_wm : wMinus R p.1 p.2 = t * B := by
        dsimp only [p, wMinus]; split_ifs <;> ring
      have hq_wp : wPlus R q.1 q.2 = -(t * A) := by
        dsimp only [q, wPlus]; split_ifs <;> ring
      have hq_wm : wMinus R q.1 q.2 = -(t * B) := by
        dsimp only [q, wMinus]; split_ifs <;> ring
      have hp_mem : p ∈ rotRect R A B := by
        refine ⟨?_, ?_⟩
        · simp only [WPlus, hp_wp, abs_of_pos (mul_pos ht0 hA)]; nlinarith
        · simp only [WMinus, hp_wm, abs_of_pos (mul_pos ht0 hB)]; nlinarith
      have hq_mem : q ∈ rotRect R A B := by
        refine ⟨?_, ?_⟩
        · simp only [WPlus, hq_wp, abs_neg, abs_of_pos (mul_pos ht0 hA)]; nlinarith
        · simp only [WMinus, hq_wm, abs_neg, abs_of_pos (mul_pos ht0 hB)]; nlinarith
      have hdist : euclidDist p q = t * Real.sqrt (2 * (A ^ 2 + B ^ 2)) := by
        rw [euclidDist_eq_W_diff R p q, hp_wp, hp_wm, hq_wp, hq_wm]
        rw [show ((t * A - -(t * A)) ^ 2 + (t * B - -(t * B)) ^ 2) / 2 =
            t ^ 2 * (2 * (A ^ 2 + B ^ 2)) by ring]
        rw [Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht0.le]
      rw [← hdist]
      exact euclidDist_le_euclidDiam hbdd hp_mem hq_mem
    by_contra! hlt
    set D := Real.sqrt (2 * (A ^ 2 + B ^ 2))
    have hD_pos : 0 < D := Real.sqrt_pos.2 (by positivity)
    set t := max (1 / 2) ((1 + euclidDiam (rotRect R A B) / D) / 2)
    have ht0 : 0 < t := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
    have ht1 : t < 1 := by
      refine max_lt (by norm_num) ?_
      have : euclidDiam (rotRect R A B) / D < 1 := (div_lt_one hD_pos).2 hlt
      linarith
    have h1 := ht_le t ht0 ht1
    have h2 : (1 + euclidDiam (rotRect R A B) / D) / 2 ≤ t := le_max_right _ _
    have h3 : (1 + euclidDiam (rotRect R A B) / D) / 2 * D ≤ t * D :=
      mul_le_mul_of_nonneg_right h2 hD_pos.le
    have h4 : (1 + euclidDiam (rotRect R A B) / D) / 2 * D =
        (D + euclidDiam (rotRect R A B)) / 2 := by
      field_simp [hD_pos.ne']
    linarith

end LatticeDisk.Maximisers
