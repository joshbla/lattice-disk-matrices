import LatticeDisk.Slope.MainTerm
import LatticeDisk.Symmetry
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Extremal geometry, localisation, and ratio limit (`thm:slope-consequences` (a)–(b))

Establishes Parts (a) and (b) of Theorem `thm:slope-consequences` in `paper/main.tex`:
- (a) Unique maximiser `(1/4, 1/4)` with `c(a, b) ≤ 4 - √8`, Taylor expansion
  `c(1/4 + u, 1/4 + v) = 4 - √8 - 4√2 (u² + v²) + O(|u|³ + |v|³)`, Hessian `-8√2 I`,
  and `O(ρ^(-1/6))` localisation of rank maximisers for real `ρ ≥ 1`.
- (b) Concavity of `c` on `Ω = [0, 1/2]²`, strict concavity on each edge of `∂Ω`,
  strict positivity `c(a, b) > 2 - √2` on `Ω \ {0, 1/2}²`, linear growth
  `c(a, b) - (2 - √2) ≥ η₂ dist((a, b), {0, 1/2}²)`, `O_K(ρ^(-1/3))` near-minimiser
  localisation, and `lim_{ρ → ∞} (max rank / min rank) = 2`.
-/

namespace LatticeDisk.Slope

open LatticeDisk Filter Topology Asymptotics

/-! ### Part (a): Unique maximiser, Taylor expansion, Hessian, and localisation -/

/-- Exact rationalization identity for a single term near `(1/2, 1/2)`. -/
private lemma sqrt_half_shift_sub {ξ ζ : ℝ} (hsum : 0 ≤ 1 + ξ + ζ) :
    Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2) - (1 + ξ + ζ) / Real.sqrt 2 =
      ((ξ - ζ) ^ 2 / 2) /
        (Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2) + (1 + ξ + ζ) / Real.sqrt 2) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set A := Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2)
  set B := (1 + ξ + ζ) / Real.sqrt 2
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hB0 : 0 ≤ B := div_nonneg hsum hsq2_pos.le
  have hdiff : A ^ 2 - B ^ 2 = (ξ - ζ) ^ 2 / 2 := by
    dsimp only [A, B]
    rw [Real.sq_sqrt (by positivity), div_pow, hsq2_sq]
    ring
  by_cases hAB : A + B = 0
  · have hA : A = 0 := by linarith
    have hB : B = 0 := by linarith
    rw [hA, hB] at hdiff
    have hξζ : ξ - ζ = 0 := by nlinarith
    simp [hA, hB, hξζ]
  · rw [eq_div_iff hAB]
    nlinarith [hdiff]

/-- Global quadratic lower bound for a single term on `[-1/2, 1/2]²`. -/
private lemma sqrt_half_shift_lb {ξ ζ : ℝ} (hξ : ξ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2))
    (hζ : ζ ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    (ξ - ζ) ^ 2 / (4 * Real.sqrt 2) ≤
      Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2) - (1 + ξ + ζ) / Real.sqrt 2 := by
  have hsum : 0 ≤ 1 + ξ + ζ := by linarith [hξ.1, hζ.1]
  rw [sqrt_half_shift_sub hsum]
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set D := Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2) + (1 + ξ + ζ) / Real.sqrt 2
  have hD_le : D ≤ 2 * Real.sqrt 2 := by
    have hA : Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2) ≤ Real.sqrt 2 := by
      refine Real.sqrt_le_sqrt ?_
      have h1 : (1 / 2 + ξ) ^ 2 ≤ 1 := by nlinarith [hξ.1, hξ.2]
      have h2 : (1 / 2 + ζ) ^ 2 ≤ 1 := by nlinarith [hζ.1, hζ.2]
      linarith
    have hB : (1 + ξ + ζ) / Real.sqrt 2 ≤ Real.sqrt 2 := by
      rw [div_le_iff₀ hsq2_pos]
      nlinarith [hξ.2, hζ.2, hsq2_sq]
    linarith
  by_cases hD0 : D = 0
  · have hA0 : Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2) = 0 := by
      have : 0 ≤ (1 + ξ + ζ) / Real.sqrt 2 := div_nonneg hsum hsq2_pos.le
      linarith [Real.sqrt_nonneg ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2)]
    have hsq0 : (1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2 = 0 := by
      have := Real.sq_sqrt (show 0 ≤ (1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2 by positivity)
      rw [hA0] at this; linarith
    have h1 : 1 / 2 + ξ = 0 := by nlinarith [sq_nonneg (1 / 2 + ξ), sq_nonneg (1 / 2 + ζ)]
    have h2 : 1 / 2 + ζ = 0 := by nlinarith [sq_nonneg (1 / 2 + ξ), sq_nonneg (1 / 2 + ζ)]
    have hξζ : ξ - ζ = 0 := by linarith
    simp [hξζ]
  · have hD_pos : 0 < D := lt_of_le_of_ne
      (add_nonneg (Real.sqrt_nonneg _) (div_nonneg hsum hsq2_pos.le)) (Ne.symm hD0)
    calc (ξ - ζ) ^ 2 / (4 * Real.sqrt 2)
        = ((ξ - ζ) ^ 2 / 2) / (2 * Real.sqrt 2) := by ring
      _ ≤ ((ξ - ζ) ^ 2 / 2) / D :=
          div_le_div_of_nonneg_left (by positivity) hD_pos hD_le

/-- Global quadratic gap on all of `Ω = [0, 1/2]²`:
`(4 - √8) - c(a, b) ≥ 2√2 ((a - 1/4)² + (b - 1/4)²)`. -/
theorem slope_max_sub_ge_quad {a b : ℝ} (hab : (a, b) ∈ Omega) :
    2 * Real.sqrt 2 * ((a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2) ≤
      (4 - Real.sqrt 8) - slope a b := by
  set u := a - 1 / 4
  set v := b - 1 / 4
  have hu : 2 * u ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by dsimp only [u]; linarith [hab.1.1], by dsimp only [u]; linarith [hab.1.2]⟩
  have hnu : -(2 * u) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by dsimp only [u]; linarith [hab.1.2], by dsimp only [u]; linarith [hab.1.1]⟩
  have hv : 2 * v ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by dsimp only [v]; linarith [hab.2.1], by dsimp only [v]; linarith [hab.2.2]⟩
  have hnv : -(2 * v) ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by dsimp only [v]; linarith [hab.2.2], by dsimp only [v]; linarith [hab.2.1]⟩
  have h1 := sqrt_half_shift_lb hu hv
  have h2 := sqrt_half_shift_lb hu hnv
  have h3 := sqrt_half_shift_lb hnu hv
  have h4 := sqrt_half_shift_lb hnu hnv
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha1 : 2 * a = 1 / 2 + 2 * u := by dsimp only [u]; ring
  have ha2 : 1 - 2 * a = 1 / 2 + -(2 * u) := by dsimp only [u]; ring
  have hb1 : 2 * b = 1 / 2 + 2 * v := by dsimp only [v]; ring
  have hb2 : 1 - 2 * b = 1 / 2 + -(2 * v) := by dsimp only [v]; ring
  rw [slope_eq, sqrt_eight_eq, ha2, ha1, hb2, hb1]
  have hsum_lin :
      (1 + 2 * u + 2 * v) / Real.sqrt 2 + (1 + 2 * u + -(2 * v)) / Real.sqrt 2 +
      (1 + -(2 * u) + 2 * v) / Real.sqrt 2 + (1 + -(2 * u) + -(2 * v)) / Real.sqrt 2 =
      2 * Real.sqrt 2 := by
    field_simp [hsq2_pos.ne']
    nlinarith [hsq2_sq]
  have hsum_quad :
      (2 * u - 2 * v) ^ 2 / (4 * Real.sqrt 2) + (2 * u - -(2 * v)) ^ 2 / (4 * Real.sqrt 2) +
      (-(2 * u) - 2 * v) ^ 2 / (4 * Real.sqrt 2) + (-(2 * u) - -(2 * v)) ^ 2 / (4 * Real.sqrt 2) =
      2 * Real.sqrt 2 * (u ^ 2 + v ^ 2) := by
    field_simp [hsq2_pos.ne']
    nlinarith [hsq2_sq]
  linarith

/-- `thm:slope-consequences`(a), upper bound: `c(a, b) ≤ 4 - √8` on `Ω`. -/
theorem slope_le_max {a b : ℝ} (hab : (a, b) ∈ Omega) :
    slope a b ≤ 4 - Real.sqrt 8 := by
  have h := slope_max_sub_ge_quad hab
  have hnn : 0 ≤ 2 * Real.sqrt 2 * ((a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2) := by positivity
  linarith

/-- `thm:slope-consequences`(a), unique maximiser: `c(a, b) = 4 - √8 ↔ (a, b) = (1/4, 1/4)` on `Ω`. -/
theorem slope_eq_max_iff {a b : ℝ} (hab : (a, b) ∈ Omega) :
    slope a b = 4 - Real.sqrt 8 ↔ (a, b) = (1 / 4, 1 / 4) := by
  constructor
  · intro heq
    have h := slope_max_sub_ge_quad hab
    rw [heq, sub_self] at h
    have hsq2_pos : 0 < 2 * Real.sqrt 2 := by positivity
    have hsum0 : (a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2 ≤ 0 := by nlinarith
    have ha : a = 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 4), sq_nonneg (b - 1 / 4)]
    have hb : b = 1 / 4 := by nlinarith [sq_nonneg (a - 1 / 4), sq_nonneg (b - 1 / 4)]
    exact Prod.ext ha hb
  · rintro ⟨rfl, rfl⟩
    exact slope_quarter

/-- Local cubic remainder bound for a single term near `(1/2, 1/2)`. -/
private lemma sqrt_half_shift_taylor_err {ξ ζ : ℝ} (hξ : |ξ| ≤ 1 / 4) (hζ : |ζ| ≤ 1 / 4) :
    |Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2) -
      (1 + ξ + ζ + (ξ - ζ) ^ 2 / 2) / Real.sqrt 2| ≤
      6 * Real.sqrt 2 * (|ξ| ^ 3 + |ζ| ^ 3) := by
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hξ_lo : (-1 / 4 : ℝ) ≤ ξ := by linarith [(abs_le.mp hξ).1]
  have hξ_hi : ξ ≤ 1 / 4 := (abs_le.mp hξ).2
  have hζ_lo : (-1 / 4 : ℝ) ≤ ζ := by linarith [(abs_le.mp hζ).1]
  have hζ_hi : ζ ≤ 1 / 4 := (abs_le.mp hζ).2
  have hsum : 0 ≤ 1 + ξ + ζ := by linarith
  set A := Real.sqrt ((1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2)
  set B := (1 + ξ + ζ) / Real.sqrt 2
  set D := A + B
  have hA_ge : 1 / (2 * Real.sqrt 2) ≤ A := by
    have hsq : (1 / (2 * Real.sqrt 2)) ^ 2 ≤ (1 / 2 + ξ) ^ 2 + (1 / 2 + ζ) ^ 2 := by
      rw [div_pow, one_pow, mul_pow, hsq2_sq]
      nlinarith
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / (2 * Real.sqrt 2))]
    exact Real.sqrt_le_sqrt hsq
  have hB_ge : 1 / (2 * Real.sqrt 2) ≤ B := by
    dsimp only [B]
    rw [div_le_div_iff₀ (by positivity) hsq2_pos]
    nlinarith
  have hD_ge : 1 / Real.sqrt 2 ≤ D := by
    have h1 : 1 / (2 * Real.sqrt 2) + 1 / (2 * Real.sqrt 2) = 1 / Real.sqrt 2 := by
      field_simp [hsq2_pos.ne']; ring
    linarith
  have hD_pos : 0 < D := lt_of_lt_of_le (by positivity) hD_ge
  -- Bound |A - 1 / √2|
  have hA_diff : |A - 1 / Real.sqrt 2| ≤ 2 * Real.sqrt 2 * (|ξ| + |ζ|) := by
    have hA_nonneg : 0 ≤ A := Real.sqrt_nonneg _
    have hA_den : 1 / Real.sqrt 2 ≤ A + 1 / Real.sqrt 2 := by linarith
    have hA_den_pos : 0 < A + 1 / Real.sqrt 2 := lt_of_lt_of_le (by positivity) hA_den
    have hsq_diff : A ^ 2 - (1 / Real.sqrt 2) ^ 2 = ξ + ζ + ξ ^ 2 + ζ ^ 2 := by
      dsimp only [A]
      rw [Real.sq_sqrt (by positivity), div_pow, one_pow, hsq2_sq]
      ring
    have hfrac : A - 1 / Real.sqrt 2 = (ξ + ζ + ξ ^ 2 + ζ ^ 2) / (A + 1 / Real.sqrt 2) := by
      rw [eq_div_iff hA_den_pos.ne']; nlinarith [hsq_diff]
    rw [hfrac, abs_div, abs_of_pos hA_den_pos]
    have hnum : |ξ + ζ + ξ ^ 2 + ζ ^ 2| ≤ 2 * (|ξ| + |ζ|) := by
      have h1 : |ξ + ζ + ξ ^ 2 + ζ ^ 2| ≤ |ξ| + |ζ| + |ξ ^ 2| + |ζ ^ 2| := by
        calc |ξ + ζ + ξ ^ 2 + ζ ^ 2|
            ≤ |ξ + ζ + ξ ^ 2| + |ζ ^ 2| := abs_add_le _ _
          _ ≤ |ξ + ζ| + |ξ ^ 2| + |ζ ^ 2| := by linarith [abs_add_le (ξ + ζ) (ξ ^ 2)]
          _ ≤ |ξ| + |ζ| + |ξ ^ 2| + |ζ ^ 2| := by linarith [abs_add_le ξ ζ]
      rw [abs_pow, abs_pow] at h1
      nlinarith [abs_nonneg ξ, abs_nonneg ζ]
    calc |ξ + ζ + ξ ^ 2 + ζ ^ 2| / (A + 1 / Real.sqrt 2)
        ≤ (2 * (|ξ| + |ζ|)) / (1 / Real.sqrt 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hA_den
      _ = 2 * Real.sqrt 2 * (|ξ| + |ζ|) := by field_simp [hsq2_pos.ne']
  -- Bound |D - √2|
  have hD_diff : |D - Real.sqrt 2| ≤ 3 * Real.sqrt 2 * (|ξ| + |ζ|) := by
    have hrew : D - Real.sqrt 2 = (A - 1 / Real.sqrt 2) + (ξ + ζ) / Real.sqrt 2 := by
      dsimp only [D, B]
      field_simp [hsq2_pos.ne']
      nlinarith [hsq2_sq]
    rw [hrew]
    have hB_diff : |(ξ + ζ) / Real.sqrt 2| ≤ Real.sqrt 2 * (|ξ| + |ζ|) := by
      rw [abs_div, abs_of_pos hsq2_pos]
      have h1 : |ξ + ζ| ≤ |ξ| + |ζ| := abs_add_le ξ ζ
      rw [div_le_iff₀ hsq2_pos]
      nlinarith [hsq2_sq, abs_nonneg ξ, abs_nonneg ζ]
    linarith [abs_add_le (A - 1 / Real.sqrt 2) ((ξ + ζ) / Real.sqrt 2)]
  -- Combine with rationalization identity
  have hrew2 : A - (1 + ξ + ζ + (ξ - ζ) ^ 2 / 2) / Real.sqrt 2 =
      ((ξ - ζ) ^ 2 / 2) * ((Real.sqrt 2 - D) / (Real.sqrt 2 * D)) := by
    have hsub : A - B = ((ξ - ζ) ^ 2 / 2) / D := sqrt_half_shift_sub hsum
    have hsplit : (1 + ξ + ζ + (ξ - ζ) ^ 2 / 2) / Real.sqrt 2 =
        B + ((ξ - ζ) ^ 2 / 2) / Real.sqrt 2 := by dsimp only [B]; ring
    rw [hsplit]
    have h1 : A - (B + ((ξ - ζ) ^ 2 / 2) / Real.sqrt 2) =
        (A - B) - ((ξ - ζ) ^ 2 / 2) / Real.sqrt 2 := by ring
    rw [h1, hsub]
    field_simp [hsq2_pos.ne', hD_pos.ne']
  rw [hrew2, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (ξ - ζ) ^ 2 / 2), abs_div,
    abs_of_pos (by positivity : 0 < Real.sqrt 2 * D), abs_sub_comm]
  have hinv : |D - Real.sqrt 2| / (Real.sqrt 2 * D) ≤ 3 * Real.sqrt 2 * (|ξ| + |ζ|) := by
    have hden : 1 ≤ Real.sqrt 2 * D := by
      have : Real.sqrt 2 * (1 / Real.sqrt 2) = 1 := by field_simp [hsq2_pos.ne']
      nlinarith
    calc |D - Real.sqrt 2| / (Real.sqrt 2 * D)
        ≤ |D - Real.sqrt 2| / 1 := div_le_div_of_nonneg_left (abs_nonneg _) zero_lt_one hden
      _ = |D - Real.sqrt 2| := div_one _
      _ ≤ 3 * Real.sqrt 2 * (|ξ| + |ζ|) := hD_diff
  have hquad : (ξ - ζ) ^ 2 / 2 ≤ |ξ| ^ 2 + |ζ| ^ 2 := by
    have h1 : (ξ - ζ) ^ 2 ≤ 2 * (ξ ^ 2 + ζ ^ 2) := by nlinarith [sq_nonneg (ξ + ζ)]
    rw [sq_abs, sq_abs]
    linarith
  have hcubic : (|ξ| ^ 2 + |ζ| ^ 2) * (|ξ| + |ζ|) ≤ 2 * (|ξ| ^ 3 + |ζ| ^ 3) := by
    have h0 : 0 ≤ (|ξ| - |ζ|) ^ 2 * (|ξ| + |ζ|) := by positivity
    nlinarith
  calc ((ξ - ζ) ^ 2 / 2) * (|D - Real.sqrt 2| / (Real.sqrt 2 * D))
      ≤ (|ξ| ^ 2 + |ζ| ^ 2) * (3 * Real.sqrt 2 * (|ξ| + |ζ|)) :=
        mul_le_mul hquad hinv (by positivity) (by positivity)
    _ = 3 * Real.sqrt 2 * ((|ξ| ^ 2 + |ζ| ^ 2) * (|ξ| + |ζ|)) := by ring
    _ ≤ 3 * Real.sqrt 2 * (2 * (|ξ| ^ 3 + |ζ| ^ 3)) :=
        mul_le_mul_of_nonneg_left hcubic (by positivity)
    _ = 6 * Real.sqrt 2 * (|ξ| ^ 3 + |ζ| ^ 3) := by ring

/-- `thm:slope-consequences`(a), Taylor expansion near `(1/4, 1/4)`:
`c(1/4 + u, 1/4 + v) = 4 - √8 - 4√2 (u² + v²) + O(|u|³ + |v|³)`. -/
theorem slope_taylor_quarter :
    (fun p : ℝ × ℝ => slope (1 / 4 + p.1) (1 / 4 + p.2) -
      (4 - Real.sqrt 8 - 4 * Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2))) =O[nhds ((0 : ℝ), (0 : ℝ))]
    (fun p : ℝ × ℝ => |p.1| ^ 3 + |p.2| ^ 3) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨192 * Real.sqrt 2, ?_⟩
  have hmem : Metric.ball ((0 : ℝ), (0 : ℝ)) (1 / 8) ∈ nhds ((0 : ℝ), (0 : ℝ)) :=
    Metric.ball_mem_nhds _ (by norm_num)
  filter_upwards [hmem] with p hp
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero] at hp
  have hu : |2 * p.1| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hp.1]
  have hnu : |-(2 * p.1)| ≤ 1 / 4 := by rwa [abs_neg]
  have hv : |2 * p.2| ≤ 1 / 4 := by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith [hp.2]
  have hnv : |-(2 * p.2)| ≤ 1 / 4 := by rwa [abs_neg]
  have h1 := sqrt_half_shift_taylor_err hu hv
  have h2 := sqrt_half_shift_taylor_err hu hnv
  have h3 := sqrt_half_shift_taylor_err hnu hv
  have h4 := sqrt_half_shift_taylor_err hnu hnv
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have ha1 : 2 * (1 / 4 + p.1) = 1 / 2 + 2 * p.1 := by ring
  have ha2 : 1 - 2 * (1 / 4 + p.1) = 1 / 2 + -(2 * p.1) := by ring
  have hb1 : 2 * (1 / 4 + p.2) = 1 / 2 + 2 * p.2 := by ring
  have hb2 : 1 - 2 * (1 / 4 + p.2) = 1 / 2 + -(2 * p.2) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |p.1| ^ 3 + |p.2| ^ 3),
    slope_eq, sqrt_eight_eq, ha2, ha1, hb2, hb1]
  set E1 := Real.sqrt ((1 / 2 + 2 * p.1) ^ 2 + (1 / 2 + 2 * p.2) ^ 2) -
    (1 + 2 * p.1 + 2 * p.2 + (2 * p.1 - 2 * p.2) ^ 2 / 2) / Real.sqrt 2
  set E2 := Real.sqrt ((1 / 2 + 2 * p.1) ^ 2 + (1 / 2 + -(2 * p.2)) ^ 2) -
    (1 + 2 * p.1 + -(2 * p.2) + (2 * p.1 - -(2 * p.2)) ^ 2 / 2) / Real.sqrt 2
  set E3 := Real.sqrt ((1 / 2 + -(2 * p.1)) ^ 2 + (1 / 2 + 2 * p.2) ^ 2) -
    (1 + -(2 * p.1) + 2 * p.2 + (-(2 * p.1) - 2 * p.2) ^ 2 / 2) / Real.sqrt 2
  set E4 := Real.sqrt ((1 / 2 + -(2 * p.1)) ^ 2 + (1 / 2 + -(2 * p.2)) ^ 2) -
    (1 + -(2 * p.1) + -(2 * p.2) + (-(2 * p.1) - -(2 * p.2)) ^ 2 / 2) / Real.sqrt 2
  have hsum_poly :
      (1 + 2 * p.1 + 2 * p.2 + (2 * p.1 - 2 * p.2) ^ 2 / 2) / Real.sqrt 2 +
      (1 + 2 * p.1 + -(2 * p.2) + (2 * p.1 - -(2 * p.2)) ^ 2 / 2) / Real.sqrt 2 +
      (1 + -(2 * p.1) + 2 * p.2 + (-(2 * p.1) - 2 * p.2) ^ 2 / 2) / Real.sqrt 2 +
      (1 + -(2 * p.1) + -(2 * p.2) + (-(2 * p.1) - -(2 * p.2)) ^ 2 / 2) / Real.sqrt 2 =
      2 * Real.sqrt 2 + 4 * Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2) := by
    field_simp [hsq2_pos.ne']
    nlinarith [hsq2_sq]
  have hrew : 4 - (Real.sqrt ((1 / 2 + 2 * p.1) ^ 2 + (1 / 2 + 2 * p.2) ^ 2) +
      Real.sqrt ((1 / 2 + 2 * p.1) ^ 2 + (1 / 2 + -(2 * p.2)) ^ 2) +
      Real.sqrt ((1 / 2 + -(2 * p.1)) ^ 2 + (1 / 2 + 2 * p.2) ^ 2) +
      Real.sqrt ((1 / 2 + -(2 * p.1)) ^ 2 + (1 / 2 + -(2 * p.2)) ^ 2)) -
      (4 - 2 * Real.sqrt 2 - 4 * Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2)) = -(E1 + E2 + E3 + E4) := by
    dsimp only [E1, E2, E3, E4]
    linarith [hsum_poly]
  rw [hrew, abs_neg]
  have hcube1 : |2 * p.1| ^ 3 + |2 * p.2| ^ 3 = 8 * (|p.1| ^ 3 + |p.2| ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; ring
  have hcube2 : |-(2 * p.1)| ^ 3 = |2 * p.1| ^ 3 := by rw [abs_neg]
  have hcube3 : |-(2 * p.2)| ^ 3 = |2 * p.2| ^ 3 := by rw [abs_neg]
  have htri : |E1 + E2 + E3 + E4| ≤ |E1| + |E2| + |E3| + |E4| := by
    calc |E1 + E2 + E3 + E4|
        ≤ |E1 + E2 + E3| + |E4| := abs_add_le _ _
      _ ≤ |E1 + E2| + |E3| + |E4| := by linarith [abs_add_le (E1 + E2) E3]
      _ ≤ |E1| + |E2| + |E3| + |E4| := by linarith [abs_add_le E1 E2]
  rw [hcube2] at h3 h4
  rw [hcube3] at h2 h4
  rw [hcube1] at h1 h2 h3 h4
  linarith

/-- Helper: first derivative of `a ↦ slope a b` at `a = 1/4` vanishes identically by symmetry. -/
lemma deriv_slope_fst_quarter (b : ℝ) :
    deriv (fun a => slope a b) (1 / 4) = 0 := by
  have heven : (fun a => slope (1 / 2 - a) b) = (fun a => slope a b) := by
    ext a; exact slope_symm_fst a b
  by_cases hdiff : DifferentiableAt ℝ (fun a => slope a b) (1 / 4)
  · have hd1 : HasDerivAt (fun a => slope a b) (deriv (fun a => slope a b) (1 / 4)) (1 / 4) :=
      hdiff.hasDerivAt
    have hsub : HasDerivAt (fun a : ℝ => 1 / 2 - a) (-1) (1 / 4) := by
      simpa using (hasDerivAt_id (1 / 4 : ℝ)).const_sub (1 / 2 : ℝ)
    have hd1' : HasDerivAt (fun a => slope a b) (deriv (fun a => slope a b) (1 / 4)) (1 / 2 - 1 / 4) := by
      rwa [show (1 / 2 : ℝ) - 1 / 4 = 1 / 4 by norm_num]
    have hd2 : HasDerivAt (fun a => slope (1 / 2 - a) b)
        (deriv (fun a => slope a b) (1 / 4) * (-1)) (1 / 4) := by
      simpa [Function.comp_def] using hd1'.comp (1 / 4) hsub
    rw [heven] at hd2
    have heq := hd1.unique hd2
    linarith
  · exact deriv_zero_of_not_differentiableAt hdiff

lemma deriv_slope_snd_quarter (a : ℝ) :
    deriv (fun b => slope a b) (1 / 4) = 0 := by
  have h : (fun b => slope a b) = (fun b => slope b a) := by ext b; exact (slope_swap a b).symm
  rw [h]
  exact deriv_slope_fst_quarter a

private lemma hasDerivAt_sqrt_linear_sq {α β c x : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => Real.sqrt ((α * t + β) ^ 2 + c))
      (α * (α * x + β) / Real.sqrt ((α * x + β) ^ 2 + c)) x := by
  have hpos : 0 < (α * x + β) ^ 2 + c := by positivity
  have hlin : HasDerivAt (fun t : ℝ => α * t + β) α x := by
    simpa using ((hasDerivAt_id x).const_mul α).add_const β
  have hsq : HasDerivAt (fun t : ℝ => (α * t + β) ^ 2 + c) (2 * (α * x + β) * α) x := by
    simpa using (hlin.pow 2).add_const c
  have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp x hsq
  refine hcomp.congr_deriv ?_
  have hs : Real.sqrt ((α * x + β) ^ 2 + c) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]

private lemma hasDerivAt_deriv_sqrt_linear_sq {α β c x : ℝ} (hc : 0 < c) :
    HasDerivAt (fun t : ℝ => α * (α * t + β) / Real.sqrt ((α * t + β) ^ 2 + c))
      (α ^ 2 * c / (Real.sqrt ((α * x + β) ^ 2 + c)) ^ 3) x := by
  have hpos : 0 < (α * x + β) ^ 2 + c := by positivity
  have hs_pos : 0 < Real.sqrt ((α * x + β) ^ 2 + c) := Real.sqrt_pos.mpr hpos
  have hnum : HasDerivAt (fun t : ℝ => α * (α * t + β)) (α * α) x := by
    have hlin : HasDerivAt (fun t : ℝ => α * t + β) α x := by
      simpa using ((hasDerivAt_id x).const_mul α).add_const β
    exact hlin.const_mul α
  have hden := hasDerivAt_sqrt_linear_sq (α := α) (β := β) (x := x) hc
  have hdiv := hnum.div hden hs_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt ((α * x + β) ^ 2 + c) ^ 2 = (α * x + β) ^ 2 + c := Real.sq_sqrt hpos.le
  field_simp [hs_pos.ne']
  nlinarith [hsq]

/-- `thm:slope-consequences`(a), second partial derivatives and Hessian at `(1/4, 1/4)`:
the Hessian matrix is `-8√2 I`. -/
theorem slope_hessian_quarter :
    !![deriv (fun a => deriv (fun x => slope x (1 / 4)) a) (1 / 4),
       deriv (fun b => deriv (fun a => slope a b) (1 / 4)) (1 / 4);
       deriv (fun a => deriv (fun b => slope a b) (1 / 4)) (1 / 4),
       deriv (fun b => deriv (fun y => slope (1 / 4) y) b) (1 / 4)] =
      (-8 * Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have hdiag : deriv (fun a => deriv (fun x => slope x (1 / 4)) a) (1 / 4) = -8 * Real.sqrt 2 := by
    have h1 : ∀ t : ℝ, slope t (1 / 4) =
        4 - 2 * Real.sqrt ((2 * t + 0) ^ 2 + (1 / 4 : ℝ)) -
            2 * Real.sqrt ((-2 * t + 1) ^ 2 + (1 / 4 : ℝ)) := by
      intro t
      rw [slope_eq]
      have ha : (1 - 2 * t) ^ 2 = (-2 * t + 1) ^ 2 := by ring
      have hb1 : (2 * (1 / 4 : ℝ)) ^ 2 = 1 / 4 := by norm_num
      have hb2 : (1 - 2 * (1 / 4 : ℝ)) ^ 2 = 1 / 4 := by norm_num
      have ha0 : (2 * t) ^ 2 = (2 * t + 0) ^ 2 := by ring
      rw [ha, hb1, hb2, ha0]
      ring
    have hderiv1 : ∀ a : ℝ, deriv (fun x => slope x (1 / 4)) a =
        -2 * (2 * (2 * a + 0) / Real.sqrt ((2 * a + 0) ^ 2 + (1 / 4 : ℝ))) -
         2 * ((-2) * (-2 * a + 1) / Real.sqrt ((-2 * a + 1) ^ 2 + (1 / 4 : ℝ))) := by
      intro a
      have heq : (fun x => slope x (1 / 4)) = fun x =>
          4 - 2 * Real.sqrt ((2 * x + 0) ^ 2 + (1 / 4 : ℝ)) -
              2 * Real.sqrt ((-2 * x + 1) ^ 2 + (1 / 4 : ℝ)) := funext h1
      rw [heq]
      have hdA := (hasDerivAt_sqrt_linear_sq (α := 2) (β := 0) (c := 1 / 4) (x := a)
        (by norm_num)).const_mul 2
      have hdB := (hasDerivAt_sqrt_linear_sq (α := -2) (β := 1) (c := 1 / 4) (x := a)
        (by norm_num)).const_mul 2
      have hd := ((hasDerivAt_const a (4 : ℝ)).fun_sub hdA).fun_sub hdB
      rw [hd.deriv]; ring
    have heq2 : (fun a => deriv (fun x => slope x (1 / 4)) a) = fun a =>
        -2 * (2 * (2 * a + 0) / Real.sqrt ((2 * a + 0) ^ 2 + (1 / 4 : ℝ))) -
         2 * ((-2) * (-2 * a + 1) / Real.sqrt ((-2 * a + 1) ^ 2 + (1 / 4 : ℝ))) := funext hderiv1
    rw [heq2]
    have hd2A := (hasDerivAt_deriv_sqrt_linear_sq (α := 2) (β := 0) (c := 1 / 4) (x := 1 / 4)
      (by norm_num)).const_mul (-2)
    have hd2B := (hasDerivAt_deriv_sqrt_linear_sq (α := -2) (β := 1) (c := 1 / 4) (x := 1 / 4)
      (by norm_num)).const_mul 2
    have hd2 := hd2A.fun_sub hd2B
    rw [hd2.deriv]
    have hval1 : (2 * (1 / 4 : ℝ) + 0) ^ 2 + (1 / 4 : ℝ) = 1 / 2 := by norm_num
    have hval2 : (-2 * (1 / 4 : ℝ) + 1) ^ 2 + (1 / 4 : ℝ) = 1 / 2 := by norm_num
    rw [hval1, hval2]
    have hsq : Real.sqrt (1 / 2 : ℝ) ^ 3 = 1 / (2 * Real.sqrt 2) := by
      have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have h12 : Real.sqrt (1 / 2 : ℝ) = 1 / Real.sqrt 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [h12, div_pow, one_pow]
      field_simp [hsq2_pos.ne']
      nlinarith [hsq2_sq]
    rw [hsq]
    have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    field_simp [hsq2_pos.ne']
    ring
  have hdiag2 : deriv (fun b => deriv (fun y => slope (1 / 4) y) b) (1 / 4) = -8 * Real.sqrt 2 := by
    have hswap : (fun b => deriv (fun y => slope (1 / 4) y) b) =
        (fun a => deriv (fun x => slope x (1 / 4)) a) := by
      ext b
      congr 1; ext y; exact (slope_swap (1 / 4) y).symm
    rw [hswap]
    exact hdiag
  have hoff1 : deriv (fun b => deriv (fun a => slope a b) (1 / 4)) (1 / 4) = 0 := by
    simp_rw [deriv_slope_fst_quarter]
    exact deriv_const _ _
  have hoff2 : deriv (fun a => deriv (fun b => slope a b) (1 / 4)) (1 / 4) = 0 := by
    simp_rw [deriv_slope_snd_quarter]
    exact deriv_const _ _
  rw [hdiag, hdiag2, hoff1, hoff2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `thm:slope-consequences`(a), localisation of rank maximisers:
every centre `(a, b) ∈ Ω` maximising `rank_F D_ρ(a, b)` for real `ρ ≥ 1` lies within
distance `O(ρ^(-1/6))` of `(1/4, 1/4)`. -/
theorem maximiser_localisation.{u} :
    ∃ K : ℝ, 0 < K ∧
      ∀ (ρ a b : ℝ), 1 ≤ ρ → (a, b) ∈ Omega →
        ∀ (F : Type u) [Field F],
          (∀ a' b' : ℝ, (a', b') ∈ Omega → (disk F ρ a' b').eRank ≤ (disk F ρ a b).eRank) →
          euclidDist (a, b) (1 / 4, 1 / 4) ≤ K * ρ ^ (-(1 : ℝ) / 6) := by
  refine ⟨Real.sqrt (13216 / Real.sqrt 2), by positivity, ?_⟩
  intro ρ a b hρ hab F _ hmax
  have hρ0 : 0 < ρ := by linarith
  have hq_mem : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ Omega :=
    ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hrank_le : (((disk F ρ (1 / 4) (1 / 4)).eRank.toNat : ℕ) : ℝ) ≤
      (((disk F ρ a b).eRank.toNat : ℕ) : ℝ) := by
    have h1 := hmax (1 / 4) (1 / 4) hq_mem
    rw [eRank_disk, eRank_disk] at h1 ⊢
    simp only [ENat.toNat_natCast]
    exact_mod_cast h1
  have hab_bd := uniform_slope_explicit hρ hab.1 hab.2 F
  have hq_bd := uniform_slope_explicit hρ hq_mem.1 hq_mem.2 F
  rw [slope_quarter] at hq_bd
  have h1 := (abs_le.mp hab_bd).2
  have h2 := (abs_le.mp hq_bd).1
  have hgap : ((4 - Real.sqrt 8) - slope a b) * ρ ≤ 2 * 13216 * ρ ^ ((2 : ℝ) / 3) := by linarith
  have hquad := slope_max_sub_ge_quad hab
  have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hd_sq : ((a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2) ≤
      (13216 / Real.sqrt 2) * ρ ^ (-(1 : ℝ) / 3) := by
    have hmul : 2 * Real.sqrt 2 * ((a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2) * ρ ≤
        2 * 13216 * ρ ^ ((2 : ℝ) / 3) := by
      have : 2 * Real.sqrt 2 * ((a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2) * ρ ≤
          ((4 - Real.sqrt 8) - slope a b) * ρ := mul_le_mul_of_nonneg_right hquad hρ0.le
      linarith
    have hdiv : (a - 1 / 4) ^ 2 + (b - 1 / 4) ^ 2 ≤
        (13216 / Real.sqrt 2) * (ρ ^ ((2 : ℝ) / 3) / ρ) := by
      have hpos : 0 < 2 * Real.sqrt 2 * ρ := by positivity
      rw [show (13216 / Real.sqrt 2) * (ρ ^ ((2 : ℝ) / 3) / ρ) =
        (2 * 13216 * ρ ^ ((2 : ℝ) / 3)) / (2 * Real.sqrt 2 * ρ) by
          field_simp [hsq2_pos.ne', hρ0.ne']]
      rw [le_div_iff₀ hpos]
      linarith
    have hrpow : ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ (-(1 : ℝ) / 3) := by
      rw [show ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ ((2 : ℝ) / 3) / ρ ^ (1 : ℝ) by rw [Real.rpow_one],
        ← Real.rpow_sub hρ0]
      norm_num
    rwa [hrpow] at hdiv
  have hsqrt := Real.sqrt_le_sqrt hd_sq
  rw [Real.sqrt_mul (by positivity)] at hsqrt
  have hrpow_sqrt : Real.sqrt (ρ ^ (-(1 : ℝ) / 3)) = ρ ^ (-(1 : ℝ) / 6) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hρ0.le]
    norm_num
  rw [hrpow_sqrt] at hsqrt
  exact hsqrt

/-! ### Part (b): Concavity, edge strict concavity, linear corner growth, localisation, ratio limit -/

/-- Minkowski inequality in `ℝ²` as convexity of `(x, y) ↦ √((α₁ x + β₁)² + (α₂ y + β₂)²)`. -/
private lemma convexOn_sqrt_affine (α₁ β₁ α₂ β₂ : ℝ) :
    ConvexOn ℝ (Set.univ : Set (ℝ × ℝ))
      (fun p : ℝ × ℝ => Real.sqrt ((α₁ * p.1 + β₁) ^ 2 + (α₂ * p.2 + β₂) ^ 2)) := by
  refine ⟨convex_univ, fun ⟨p₁, p₂⟩ _ ⟨q₁, q₂⟩ _ t s ht hs hts => ?_⟩
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  set u₁ := α₁ * p₁ + β₁
  set u₂ := α₂ * p₂ + β₂
  set v₁ := α₁ * q₁ + β₁
  set v₂ := α₂ * q₂ + β₂
  have hlin1 : α₁ * (t * p₁ + s * q₁) + β₁ = t * u₁ + s * v₁ := by
    dsimp only [u₁, v₁]
    calc α₁ * (t * p₁ + s * q₁) + β₁ = α₁ * (t * p₁ + s * q₁) + (t + s) * β₁ := by rw [hts, one_mul]
      _ = t * (α₁ * p₁ + β₁) + s * (α₁ * q₁ + β₁) := by ring
  have hlin2 : α₂ * (t * p₂ + s * q₂) + β₂ = t * u₂ + s * v₂ := by
    dsimp only [u₂, v₂]
    calc α₂ * (t * p₂ + s * q₂) + β₂ = α₂ * (t * p₂ + s * q₂) + (t + s) * β₂ := by rw [hts, one_mul]
      _ = t * (α₂ * p₂ + β₂) + s * (α₂ * q₂ + β₂) := by ring
  rw [hlin1, hlin2]
  have hrhs0 : 0 ≤ t * Real.sqrt (u₁ ^ 2 + u₂ ^ 2) + s * Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by
    positivity
  rw [← Real.sqrt_sq hrhs0]
  refine Real.sqrt_le_sqrt ?_
  have hcs : u₁ * v₁ + u₂ * v₂ ≤ Real.sqrt (u₁ ^ 2 + u₂ ^ 2) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine le_trans (le_abs_self _) ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (u₁ * v₂ - u₂ * v₁)])
  have hsq1 : Real.sqrt (u₁ ^ 2 + u₂ ^ 2) ^ 2 = u₁ ^ 2 + u₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (v₁ ^ 2 + v₂ ^ 2) ^ 2 = v₁ ^ 2 + v₂ ^ 2 := Real.sq_sqrt (by positivity)
  have hts0 : 0 ≤ t * s := mul_nonneg ht hs
  calc (t * u₁ + s * v₁) ^ 2 + (t * u₂ + s * v₂) ^ 2
      = t ^ 2 * (u₁ ^ 2 + u₂ ^ 2) + s ^ 2 * (v₁ ^ 2 + v₂ ^ 2) +
          2 * (t * s) * (u₁ * v₁ + u₂ * v₂) := by ring
    _ ≤ t ^ 2 * (u₁ ^ 2 + u₂ ^ 2) + s ^ 2 * (v₁ ^ 2 + v₂ ^ 2) +
          2 * (t * s) * (Real.sqrt (u₁ ^ 2 + u₂ ^ 2) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2)) := by
        nlinarith [mul_le_mul_of_nonneg_left hcs hts0]
    _ = (t * Real.sqrt (u₁ ^ 2 + u₂ ^ 2) + s * Real.sqrt (v₁ ^ 2 + v₂ ^ 2)) ^ 2 := by
        have hA : t ^ 2 * Real.sqrt (u₁ ^ 2 + u₂ ^ 2) ^ 2 = t ^ 2 * (u₁ ^ 2 + u₂ ^ 2) := by rw [hsq1]
        have hB : s ^ 2 * Real.sqrt (v₁ ^ 2 + v₂ ^ 2) ^ 2 = s ^ 2 * (v₁ ^ 2 + v₂ ^ 2) := by rw [hsq2]
        have hexp : (t * Real.sqrt (u₁ ^ 2 + u₂ ^ 2) + s * Real.sqrt (v₁ ^ 2 + v₂ ^ 2)) ^ 2 =
            t ^ 2 * Real.sqrt (u₁ ^ 2 + u₂ ^ 2) ^ 2 + s ^ 2 * Real.sqrt (v₁ ^ 2 + v₂ ^ 2) ^ 2 +
            2 * (t * s) * (Real.sqrt (u₁ ^ 2 + u₂ ^ 2) * Real.sqrt (v₁ ^ 2 + v₂ ^ 2)) := by ring
        linarith

/-- `thm:slope-consequences`(b): `c` is concave on `ℝ × ℝ` (and hence on `Ω`). -/
theorem slope_concaveOn_univ :
    ConcaveOn ℝ (Set.univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ => slope p.1 p.2) := by
  have h1 := convexOn_sqrt_affine 2 0 2 0
  have h2 := convexOn_sqrt_affine 2 0 (-2) 1
  have h3 := convexOn_sqrt_affine (-2) 1 2 0
  have h4 := convexOn_sqrt_affine (-2) 1 (-2) 1
  have hsum : ConvexOn ℝ (Set.univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ =>
      Real.sqrt ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
      Real.sqrt ((2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2) +
      Real.sqrt ((1 - 2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
      Real.sqrt ((1 - 2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2)) := by
    have heq : (fun p : ℝ × ℝ =>
        Real.sqrt ((2 * p.1 + 0) ^ 2 + (2 * p.2 + 0) ^ 2) +
        Real.sqrt ((2 * p.1 + 0) ^ 2 + (-2 * p.2 + 1) ^ 2) +
        Real.sqrt ((-2 * p.1 + 1) ^ 2 + (2 * p.2 + 0) ^ 2) +
        Real.sqrt ((-2 * p.1 + 1) ^ 2 + (-2 * p.2 + 1) ^ 2)) =
        (fun p : ℝ × ℝ =>
        Real.sqrt ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
        Real.sqrt ((2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2)) := by
      ext p; ring_nf
    rw [← heq]
    exact ((h1.add h2).add h3).add h4
  have hconc : ConcaveOn ℝ (Set.univ : Set (ℝ × ℝ)) (fun p : ℝ × ℝ =>
      (4 : ℝ) + -(Real.sqrt ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
        Real.sqrt ((2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2))) :=
    (concaveOn_const (4 : ℝ) convex_univ).add hsum.neg
  have heq : (fun p : ℝ × ℝ => slope p.1 p.2) = fun p =>
      (4 : ℝ) + -(Real.sqrt ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
        Real.sqrt ((2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2)) := by
    ext p; rw [slope_eq]; ring
  rwa [heq]

theorem slope_concaveOn_omega :
    ConcaveOn ℝ Omega (fun p : ℝ × ℝ => slope p.1 p.2) :=
  slope_concaveOn_univ.subset (Set.subset_univ _) ((convex_Icc _ _).prod (convex_Icc _ _))

/-- Strict convexity of `x ↦ √(1 + (α x + β)²)` for `α ≠ 0`. -/
private lemma strictConvexOn_sqrt_one_add_sq {α β : ℝ} (hα : α ≠ 0) :
    StrictConvexOn ℝ (Set.univ : Set ℝ) (fun x : ℝ => Real.sqrt (1 + (α * x + β) ^ 2)) := by
  refine ⟨convex_univ, fun x _ y _ hxy t s ht hs hts => ?_⟩
  simp only [smul_eq_mul]
  set u := α * x + β
  set v := α * y + β
  have huv : u ≠ v := by
    intro heq
    apply hxy
    have : α * (x - y) = 0 := by dsimp only [u, v] at heq; linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · exact (hα h0).elim
    · linarith
  have hlin : α * (t * x + s * y) + β = t * u + s * v := by
    dsimp only [u, v]
    calc α * (t * x + s * y) + β = α * (t * x + s * y) + (t + s) * β := by rw [hts, one_mul]
      _ = t * (α * x + β) + s * (α * y + β) := by ring
  rw [hlin]
  have hrhs0 : 0 ≤ t * Real.sqrt (1 + u ^ 2) + s * Real.sqrt (1 + v ^ 2) := by positivity
  rw [← Real.sqrt_sq hrhs0]
  refine Real.sqrt_lt_sqrt (by positivity) ?_
  have hcs : 1 + u * v < Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]
    have hdiff : (1 + u * v) ^ 2 < (1 + u ^ 2) * (1 + v ^ 2) := by
      have hpos : 0 < (u - v) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr huv)
      nlinarith
    have h1 : |1 + u * v| < Real.sqrt ((1 + u ^ 2) * (1 + v ^ 2)) := by
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hdiff
    exact lt_of_le_of_lt (le_abs_self _) h1
  have hsq1 : Real.sqrt (1 + u ^ 2) ^ 2 = 1 + u ^ 2 := Real.sq_sqrt (by positivity)
  have hsq2 : Real.sqrt (1 + v ^ 2) ^ 2 = 1 + v ^ 2 := Real.sq_sqrt (by positivity)
  have hts_pos : 0 < t * s := mul_pos ht hs
  calc 1 + (t * u + s * v) ^ 2
      = (t + s) ^ 2 + (t * u + s * v) ^ 2 := by rw [hts, one_pow]
    _ = t ^ 2 * (1 + u ^ 2) + s ^ 2 * (1 + v ^ 2) + 2 * (t * s) * (1 + u * v) := by ring
    _ < t ^ 2 * (1 + u ^ 2) + s ^ 2 * (1 + v ^ 2) +
          2 * (t * s) * (Real.sqrt (1 + u ^ 2) * Real.sqrt (1 + v ^ 2)) := by nlinarith
    _ = (t * Real.sqrt (1 + u ^ 2) + s * Real.sqrt (1 + v ^ 2)) ^ 2 := by nlinarith [hsq1, hsq2]

/-- `thm:slope-consequences`(b): `c` is strictly concave on each of the four edges of `∂Ω`. -/
theorem slope_strictConcaveOn_edge_bottom :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun a => slope a 0) := by
  have h1 := (strictConvexOn_sqrt_one_add_sq (α := 2) (β := 0) (by norm_num)).subset
    (Set.subset_univ _) (convex_Icc (0 : ℝ) (1 / 2))
  have h2 := (strictConvexOn_sqrt_one_add_sq (α := -2) (β := 1) (by norm_num)).subset
    (Set.subset_univ _) (convex_Icc (0 : ℝ) (1 / 2))
  have hconc := (concaveOn_const (3 : ℝ) (convex_Icc (0 : ℝ) (1 / 2))).add_strictConcaveOn (h1.add h2).neg
  refine ⟨convex_Icc _ _, fun x hx y hy hxy t s ht hs hts => ?_⟩
  have hineq := hconc.2 hx hy hxy ht hs hts
  simp only [Pi.add_apply, Pi.neg_apply] at hineq
  have hconv : t • x + s • y ∈ Set.Icc (0 : ℝ) (1 / 2) := convex_Icc (0 : ℝ) (1 / 2) hx hy ht.le hs.le hts
  dsimp only
  rw [slope_edge_zero hx, slope_edge_zero hy, slope_edge_zero hconv]
  have heq : ∀ z : ℝ, (3 : ℝ) + -(Real.sqrt (1 + (2 * z + 0) ^ 2) +
      Real.sqrt (1 + (-2 * z + 1) ^ 2)) =
      3 - Real.sqrt (1 + 4 * z ^ 2) - Real.sqrt (1 + (1 - 2 * z) ^ 2) := by
    intro z
    have e1 : 1 + (2 * z + 0) ^ 2 = 1 + 4 * z ^ 2 := by ring
    have e2 : 1 + (-2 * z + 1) ^ 2 = 1 + (1 - 2 * z) ^ 2 := by ring
    rw [e1, e2]; ring
  simpa only [heq] using hineq

theorem slope_strictConcaveOn_edge_top :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun a => slope a (1 / 2)) := by
  have h : (fun a => slope a (1 / 2)) = (fun a => slope a 0) := by
    ext a
    rw [← slope_symm_snd, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num]
  rw [h]
  exact slope_strictConcaveOn_edge_bottom

theorem slope_strictConcaveOn_edge_left :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun b => slope 0 b) := by
  have h : (fun b => slope 0 b) = (fun b => slope b 0) := by
    ext b; exact (slope_swap 0 b).symm
  rw [h]
  exact slope_strictConcaveOn_edge_bottom

theorem slope_strictConcaveOn_edge_right :
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun b => slope (1 / 2) b) := by
  have h : (fun b => slope (1 / 2) b) = (fun b => slope b 0) := by
    ext b
    rw [← slope_swap, ← slope_symm_snd, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num]
  rw [h]
  exact slope_strictConcaveOn_edge_bottom

/-- Explicit corner-growth constant `η₂ = 2√2 (1 + √2 - √5) > 0`. -/
noncomputable def eta2 : ℝ := 2 * Real.sqrt 2 * (1 + Real.sqrt 2 - Real.sqrt 5)

lemma alpha_pos : 0 < 1 + Real.sqrt 2 - Real.sqrt 5 := by
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hsq2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h1 : Real.sqrt 5 < 1 + Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 + Real.sqrt 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by nlinarith [hsq2, hsq2_gt])
  linarith

lemma eta2_pos : 0 < eta2 := by
  unfold eta2
  exact mul_pos (by positivity) alpha_pos

lemma slope_quarter_zero : slope (1 / 4) 0 = 3 - Real.sqrt 5 := by
  rw [slope_edge_zero ⟨by norm_num, by norm_num⟩]
  have h1 : (1 : ℝ) + 4 * (1 / 4 : ℝ) ^ 2 = 5 / 4 := by norm_num
  have h2 : (1 : ℝ) + (1 - 2 * (1 / 4 : ℝ)) ^ 2 = 5 / 4 := by norm_num
  rw [h1, h2]
  have hsq : Real.sqrt (5 / 4 : ℝ) = Real.sqrt 5 / 2 := by
    rw [Real.sqrt_div (by norm_num)]
    have : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [this]
  rw [hsq]
  ring

/-- Linear corner growth on `[0, 1/4]²` by pure concavity from `(0, 0)`. -/
private lemma slope_sub_min_ge_quarter_square {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 4)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    eta2 * Real.sqrt (a ^ 2 + b ^ 2) ≤ slope a b - (2 - Real.sqrt 2) := by
  set α := 1 + Real.sqrt 2 - Real.sqrt 5
  have hα0 : 0 < α := alpha_pos
  have hα_le_max : α ≤ (4 - Real.sqrt 8) - (2 - Real.sqrt 2) := by
    rw [sqrt_eight_eq]
    have hsq2_lt : Real.sqrt 2 < 3 / 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hsq5_gt : 2 < Real.sqrt 5 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    dsimp only [α]
    linarith
  have hfar : ∀ x y : ℝ, x ∈ Set.Icc (0 : ℝ) (1 / 4) → y ∈ Set.Icc (0 : ℝ) (1 / 4) →
      (x = 1 / 4 ∨ y = 1 / 4) → α ≤ slope x y - (2 - Real.sqrt 2) := by
    intro x y hx hy hxy
    rcases hxy with rfl | rfl
    · -- (1/4, y) = (1 - 4y) (1/4, 0) + (4y) (1/4, 1/4)
      have hconv := slope_concaveOn_univ.2 (Set.mem_univ ((1 / 4 : ℝ), (0 : ℝ)))
        (Set.mem_univ ((1 / 4 : ℝ), (1 / 4 : ℝ))) (show 0 ≤ 1 - 4 * y by linarith [hy.2])
        (show 0 ≤ 4 * y by linarith [hy.1]) (by ring)
      have hpt : (1 - 4 * y) • ((1 / 4 : ℝ), (0 : ℝ)) + (4 * y) • ((1 / 4 : ℝ), (1 / 4 : ℝ)) =
          ((1 / 4 : ℝ), y) := by
        ext <;> simp <;> ring
      rw [hpt] at hconv
      simp only [smul_eq_mul, slope_quarter_zero, slope_quarter] at hconv
      dsimp only [α] at hα_le_max ⊢
      nlinarith [hy.1, hy.2, hα_le_max]
    · -- (x, 1/4) has same slope as (1/4, x)
      rw [← slope_swap]
      have hconv := slope_concaveOn_univ.2 (Set.mem_univ ((1 / 4 : ℝ), (0 : ℝ)))
        (Set.mem_univ ((1 / 4 : ℝ), (1 / 4 : ℝ))) (show 0 ≤ 1 - 4 * x by linarith [hx.2])
        (show 0 ≤ 4 * x by linarith [hx.1]) (by ring)
      have hpt : (1 - 4 * x) • ((1 / 4 : ℝ), (0 : ℝ)) + (4 * x) • ((1 / 4 : ℝ), (1 / 4 : ℝ)) =
          ((1 / 4 : ℝ), x) := by
        ext <;> simp <;> ring
      rw [hpt] at hconv
      simp only [smul_eq_mul, slope_quarter_zero, slope_quarter] at hconv
      dsimp only [α] at hα_le_max ⊢
      nlinarith [hx.1, hx.2, hα_le_max]
  set M := max a b
  by_cases hM0 : M = 0
  · have ha0 : a = 0 := le_antisymm (le_trans (le_max_left a b) (le_of_eq hM0)) ha.1
    have hb0 : b = 0 := le_antisymm (le_trans (le_max_right a b) (le_of_eq hM0)) hb.1
    subst ha0; subst hb0
    simp [slope_zero_zero]
  · have hM_pos : 0 < M := lt_of_le_of_ne (le_trans ha.1 (le_max_left a b)) (Ne.symm hM0)
    have hM_le : M ≤ 1 / 4 := max_le ha.2 hb.2
    set t := 4 * M
    have ht_pos : 0 < t := by positivity
    have ht_le : t ≤ 1 := by dsimp only [t]; linarith
    set a₁ := a / t
    set b₁ := b / t
    have ha₁ : a₁ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
      refine ⟨div_nonneg ha.1 ht_pos.le, ?_⟩
      rw [div_le_iff₀ ht_pos]
      dsimp only [t]; linarith [le_max_left a b]
    have hb₁ : b₁ ∈ Set.Icc (0 : ℝ) (1 / 4) := by
      refine ⟨div_nonneg hb.1 ht_pos.le, ?_⟩
      rw [div_le_iff₀ ht_pos]
      dsimp only [t]; linarith [le_max_right a b]
    have hor : a₁ = 1 / 4 ∨ b₁ = 1 / 4 := by
      rcases le_total a b with hle | hle
      · right
        have hMb : M = b := max_eq_right hle
        have hb_pos : 0 < b := hMb ▸ hM_pos
        dsimp only [b₁, t]; rw [hMb]; field_simp [hb_pos.ne']
      · left
        have hMa : M = a := max_eq_left hle
        have ha_pos : 0 < a := hMa ▸ hM_pos
        dsimp only [a₁, t]; rw [hMa]; field_simp [ha_pos.ne']
    have hfar_ab := hfar a₁ b₁ ha₁ hb₁ hor
    have hconv := slope_concaveOn_univ.2 (Set.mem_univ ((0 : ℝ), (0 : ℝ)))
      (Set.mem_univ (a₁, b₁)) (show 0 ≤ 1 - t by linarith) ht_pos.le (by ring)
    have hpt : (1 - t) • ((0 : ℝ), (0 : ℝ)) + t • (a₁, b₁) = (a, b) := by
      ext <;> simp [a₁, b₁, mul_div_cancel₀ _ ht_pos.ne']
    rw [hpt] at hconv
    dsimp only at hconv
    rw [slope_zero_zero] at hconv
    simp only [smul_eq_mul] at hconv
    have hlin_M : 4 * α * M ≤ slope a b - (2 - Real.sqrt 2) := by
      have : t * α ≤ slope a b - (2 - Real.sqrt 2) := by nlinarith
      dsimp only [t] at this
      linarith
    have hsqrt_le : Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt 2 * M := by
      rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg 2) hM_pos.le)]
      refine Real.sqrt_le_sqrt ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have h1 : a ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ ha.1 (le_max_left a b) 2
      have h2 : b ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hb.1 (le_max_right a b) 2
      linarith
    have heta_eq : eta2 * (Real.sqrt 2 * M) = 4 * α * M := by
      unfold eta2
      have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      dsimp only [α]
      calc 2 * Real.sqrt 2 * (1 + Real.sqrt 2 - Real.sqrt 5) * (Real.sqrt 2 * M)
          = 2 * (Real.sqrt 2 * Real.sqrt 2) * (1 + Real.sqrt 2 - Real.sqrt 5) * M := by ring
        _ = 4 * (1 + Real.sqrt 2 - Real.sqrt 5) * M := by rw [hsq2]; ring
    calc eta2 * Real.sqrt (a ^ 2 + b ^ 2)
        ≤ eta2 * (Real.sqrt 2 * M) := mul_le_mul_of_nonneg_left hsqrt_le eta2_pos.le
      _ = 4 * α * M := heta_eq
      _ ≤ slope a b - (2 - Real.sqrt 2) := hlin_M

/-- `thm:slope-consequences`(b), explicit linear growth away from `{0, 1/2}²`:
`c(a, b) - (2 - √2) ≥ η₂ dist((a, b), {0, 1/2}²)`. -/
theorem slope_sub_min_ge_explicit {a b : ℝ} (hab : (a, b) ∈ Omega) :
    eta2 * distToCorners a b ≤ slope a b - (2 - Real.sqrt 2) := by
  rw [distToCorners_eq_min_coords hab.1 hab.2]
  set a' := min a (1 / 2 - a)
  set b' := min b (1 / 2 - b)
  have ha' : a' ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    refine ⟨le_min hab.1.1 (by linarith [hab.1.2]), ?_⟩
    dsimp only [a']
    rcases le_total a (1 / 2 - a) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hb' : b' ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    refine ⟨le_min hab.2.1 (by linarith [hab.2.2]), ?_⟩
    dsimp only [b']
    rcases le_total b (1 / 2 - b) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  have hslope_eq : slope a b = slope a' b' := by
    have h1 : slope a b = slope a' b := by
      dsimp only [a']
      rcases le_total a (1 / 2 - a) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, slope_symm_fst]
    have h2 : slope a' b = slope a' b' := by
      dsimp only [b']
      rcases le_total b (1 / 2 - b) with h | h
      · rw [min_eq_left h]
      · rw [min_eq_right h, slope_symm_snd]
    exact h1.trans h2
  rw [hslope_eq]
  exact slope_sub_min_ge_quarter_square ha' hb'

/-- `thm:slope-consequences`(b), linear growth away from corners (existential constant form). -/
theorem slope_linear_corner_growth :
    ∃ η₂ : ℝ, 0 < η₂ ∧
      ∀ a b : ℝ, (a, b) ∈ Omega → η₂ * distToCorners a b ≤ slope a b - (2 - Real.sqrt 2) :=
  ⟨eta2, eta2_pos, fun _ _ hab => slope_sub_min_ge_explicit hab⟩

/-- `thm:slope-consequences`(b): `c(a, b) > 2 - √2` for all `(a, b) ∈ Ω \ {0, 1/2}²`. -/
theorem slope_gt_min {a b : ℝ} (hab : (a, b) ∈ Omega) (hnc : (a, b) ∉ omegaCorners) :
    2 - Real.sqrt 2 < slope a b := by
  have hlin := slope_sub_min_ge_explicit hab
  have hdist_pos : 0 < distToCorners a b := by
    rw [distToCorners_eq_min_coords hab.1 hab.2]
    refine Real.sqrt_pos.mpr ?_
    by_contra! hle
    have ha0 : min a (1 / 2 - a) = 0 := by
      nlinarith [sq_nonneg (min a (1 / 2 - a)), sq_nonneg (min b (1 / 2 - b))]
    have hb0 : min b (1 / 2 - b) = 0 := by
      nlinarith [sq_nonneg (min a (1 / 2 - a)), sq_nonneg (min b (1 / 2 - b))]
    have ha_c : a = 0 ∨ a = 1 / 2 := by
      rcases min_cases a (1 / 2 - a) with ⟨h, _⟩ | ⟨h, _⟩
      · left; linarith
      · right; linarith
    have hb_c : b = 0 ∨ b = 1 / 2 := by
      rcases min_cases b (1 / 2 - b) with ⟨h, _⟩ | ⟨h, _⟩
      · left; linarith
      · right; linarith
    exact hnc ⟨by simpa using ha_c, by simpa using hb_c⟩
  have hpos : 0 < eta2 * distToCorners a b := mul_pos eta2_pos hdist_pos
  linarith

/-- The set of real-valued ranks over `Ω` equals the set over all of `ℝ²`. -/
lemma range_eRank_eq_image_omega (F : Type*) [Field F] (ρ : ℝ) :
    (Set.range fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) =
      (fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega := by
  apply Set.Subset.antisymm
  · rintro r ⟨⟨a, b⟩, rfl⟩
    obtain ⟨a', ha', b', hb', heq⟩ := exists_reduced_centre a b
    refine ⟨(a', b'), ⟨ha', hb'⟩, ?_⟩
    dsimp only
    rw [heq ρ F]
  · rintro r ⟨p, _, rfl⟩
    exact ⟨p, rfl⟩

/-- `thm:slope-consequences`(b), near-minimiser localisation:
every centre `(a, b) ∈ Ω` with `rank_F D_ρ(a, b) ≤ min_Ω rank_F D_ρ + K ρ^(2/3)` lies within
`O_K(ρ^(-1/3))` of `{0, 1/2}²`. -/
theorem near_minimiser_localisation.{u} (K : ℝ) :
    ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (ρ a b : ℝ), 1 ≤ ρ → (a, b) ∈ Omega →
        ∀ (F : Type u) [Field F],
          (((disk F ρ a b).eRank.toNat : ℕ) : ℝ) ≤
            sInf ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) +
              K * ρ ^ ((2 : ℝ) / 3) →
          distToCorners a b ≤ C_K * ρ ^ (-(1 : ℝ) / 3) := by
  refine ⟨(max K 0 + 2 * 13216) / eta2, div_pos (by linarith [le_max_right K 0]) eta2_pos, ?_⟩
  intro ρ a b hρ hab F _ hnear
  have hρ0 : 0 < ρ := by linarith
  have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ Omega :=
    ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
  have hbdd : BddBelow ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) :=
    ⟨0, by rintro _ ⟨p, _, rfl⟩; exact Nat.cast_nonneg _⟩
  have hinf_le : sInf ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) ≤
      (((disk F ρ 0 0).eRank.toNat : ℕ) : ℝ) :=
    csInf_le hbdd ⟨(0, 0), h00_mem, rfl⟩
  have hab_bd := (abs_le.mp (uniform_slope_explicit hρ hab.1 hab.2 F)).1
  have h00_bd := (abs_le.mp (uniform_slope_explicit hρ h00_mem.1 h00_mem.2 F)).2
  rw [slope_zero_zero] at h00_bd
  have hrpow0 : 0 ≤ ρ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hρ0.le _
  have hK_le : K * ρ ^ ((2 : ℝ) / 3) ≤ max K 0 * ρ ^ ((2 : ℝ) / 3) :=
    mul_le_mul_of_nonneg_right (le_max_left K 0) hrpow0
  have hgap : (slope a b - (2 - Real.sqrt 2)) * ρ ≤ (max K 0 + 2 * 13216) * ρ ^ ((2 : ℝ) / 3) := by
    linarith
  have hlin := slope_sub_min_ge_explicit hab
  have hmul : eta2 * distToCorners a b * ρ ≤ (max K 0 + 2 * 13216) * ρ ^ ((2 : ℝ) / 3) := by
    have : eta2 * distToCorners a b * ρ ≤ (slope a b - (2 - Real.sqrt 2)) * ρ :=
      mul_le_mul_of_nonneg_right hlin hρ0.le
    linarith
  have hrpow_div : ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ (-(1 : ℝ) / 3) := by
    rw [show ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ ((2 : ℝ) / 3) / ρ ^ (1 : ℝ) by rw [Real.rpow_one],
      ← Real.rpow_sub hρ0]
    norm_num
  rw [← hrpow_div, show (max K 0 + 2 * 13216) / eta2 * (ρ ^ ((2 : ℝ) / 3) / ρ) =
    ((max K 0 + 2 * 13216) * ρ ^ ((2 : ℝ) / 3)) / (eta2 * ρ) by
      field_simp [eta2_pos.ne', hρ0.ne']]
  rw [le_div_iff₀ (mul_pos eta2_pos hρ0)]
  linarith

/-- `thm:slope-consequences`(b), ratio limit:
`lim_{ρ → ∞} (max_{a, b} rank_F D_ρ(a, b)) / (min_{a, b} rank_F D_ρ(a, b)) = 2`
(holds identically whether the extrema are taken over `ℝ × ℝ` or over `Ω = [0, 1/2]²`). -/
theorem tendsto_max_div_min_eRank (F : Type*) [Field F] :
    Tendsto (fun ρ : ℝ =>
        sSup (Set.range fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) /
        sInf (Set.range fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)))
      atTop (nhds 2) := by
  have hneg_rpow : Tendsto (fun ρ : ℝ => ρ ^ (-(1 / 3 : ℝ))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have hmax_tendsto : Tendsto (fun ρ : ℝ =>
      sSup (Set.range fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) / ρ)
      atTop (nhds (4 - Real.sqrt 8)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun ρ : ℝ => (4 - Real.sqrt 8) - 13216 * ρ ^ (-(1 / 3 : ℝ)))
      (h := fun ρ : ℝ => (4 - Real.sqrt 8) + 13216 * ρ ^ (-(1 / 3 : ℝ))) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.sub (hneg_rpow.const_mul 13216)
    · simpa using tendsto_const_nhds.add (hneg_rpow.const_mul 13216)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
      have hρ0 : 0 < ρ := by linarith
      rw [range_eRank_eq_image_omega]
      have hbdd : BddAbove ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) := by
        refine ⟨(4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3), ?_⟩
        rintro _ ⟨p, hp, rfl⟩
        have h1 := (abs_le.mp (uniform_slope_explicit hρ hp.1 hp.2 F)).2
        have h2 := slope_le_max hp
        nlinarith
      have hq_mem : ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∈ Omega :=
        ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
      have hle : (((disk F ρ (1 / 4) (1 / 4)).eRank.toNat : ℕ) : ℝ) ≤
          sSup ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) :=
        le_csSup hbdd ⟨(1 / 4, 1 / 4), hq_mem, rfl⟩
      have hq_bd := (abs_le.mp (uniform_slope_explicit hρ hq_mem.1 hq_mem.2 F)).1
      rw [slope_quarter] at hq_bd
      have hrpow_div : ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ (-(1 / 3 : ℝ)) := by
        rw [show ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ ((2 : ℝ) / 3) / ρ ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hρ0]; norm_num
      rw [le_div_iff₀ hρ0]
      have hmul : ((4 - Real.sqrt 8) - 13216 * ρ ^ (-(1 / 3 : ℝ))) * ρ =
          (4 - Real.sqrt 8) * ρ - 13216 * ρ ^ ((2 : ℝ) / 3) := by
        rw [← hrpow_div]; field_simp [hρ0.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
      have hρ0 : 0 < ρ := by linarith
      rw [range_eRank_eq_image_omega]
      have hne : ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega).Nonempty :=
        ⟨_, (0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩
      have hsup_le : sSup ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) ≤
          (4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3) := by
        refine csSup_le hne ?_
        rintro _ ⟨p, hp, rfl⟩
        have h1 := (abs_le.mp (uniform_slope_explicit hρ hp.1 hp.2 F)).2
        have h2 := slope_le_max hp
        nlinarith
      have hrpow_div : ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ (-(1 / 3 : ℝ)) := by
        rw [show ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ ((2 : ℝ) / 3) / ρ ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hρ0]; norm_num
      rw [div_le_iff₀ hρ0]
      have hmul : ((4 - Real.sqrt 8) + 13216 * ρ ^ (-(1 / 3 : ℝ))) * ρ =
          (4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3) := by
        rw [← hrpow_div]; field_simp [hρ0.ne']
      linarith
  have hmin_tendsto : Tendsto (fun ρ : ℝ =>
      sInf (Set.range fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) / ρ)
      atTop (nhds (2 - Real.sqrt 2)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
      (g := fun ρ : ℝ => (2 - Real.sqrt 2) - 13216 * ρ ^ (-(1 / 3 : ℝ)))
      (h := fun ρ : ℝ => (2 - Real.sqrt 2) + 13216 * ρ ^ (-(1 / 3 : ℝ))) ?_ ?_ ?_ ?_
    · simpa using tendsto_const_nhds.sub (hneg_rpow.const_mul 13216)
    · simpa using tendsto_const_nhds.add (hneg_rpow.const_mul 13216)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
      have hρ0 : 0 < ρ := by linarith
      rw [range_eRank_eq_image_omega]
      have hne : ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega).Nonempty :=
        ⟨_, (0, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩, rfl⟩
      have hinf_ge : (2 - Real.sqrt 2) * ρ - 13216 * ρ ^ ((2 : ℝ) / 3) ≤
          sInf ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) := by
        refine le_csInf hne ?_
        rintro _ ⟨p, hp, rfl⟩
        have h1 := (abs_le.mp (uniform_slope_explicit hρ hp.1 hp.2 F)).1
        have h2 := slope_sub_min_ge_explicit hp
        have h3 : 0 ≤ eta2 * distToCorners p.1 p.2 :=
          mul_nonneg eta2_pos.le (by rw [distToCorners_eq_min_coords hp.1 hp.2]; exact Real.sqrt_nonneg _)
        nlinarith
      have hrpow_div : ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ (-(1 / 3 : ℝ)) := by
        rw [show ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ ((2 : ℝ) / 3) / ρ ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hρ0]; norm_num
      rw [le_div_iff₀ hρ0]
      have hmul : ((2 - Real.sqrt 2) - 13216 * ρ ^ (-(1 / 3 : ℝ))) * ρ =
          (2 - Real.sqrt 2) * ρ - 13216 * ρ ^ ((2 : ℝ) / 3) := by
        rw [← hrpow_div]; field_simp [hρ0.ne']
      linarith
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
      have hρ0 : 0 < ρ := by linarith
      rw [range_eRank_eq_image_omega]
      have hbdd : BddBelow ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) :=
        ⟨0, by rintro _ ⟨p, _, rfl⟩; exact Nat.cast_nonneg _⟩
      have h00_mem : ((0 : ℝ), (0 : ℝ)) ∈ Omega :=
        ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by norm_num⟩⟩
      have hinf_le : sInf ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) ≤
          (((disk F ρ 0 0).eRank.toNat : ℕ) : ℝ) :=
        csInf_le hbdd ⟨(0, 0), h00_mem, rfl⟩
      have h00_bd := (abs_le.mp (uniform_slope_explicit hρ h00_mem.1 h00_mem.2 F)).2
      rw [slope_zero_zero] at h00_bd
      have hrpow_div : ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ (-(1 / 3 : ℝ)) := by
        rw [show ρ ^ ((2 : ℝ) / 3) / ρ = ρ ^ ((2 : ℝ) / 3) / ρ ^ (1 : ℝ) by rw [Real.rpow_one],
          ← Real.rpow_sub hρ0]; norm_num
      rw [div_le_iff₀ hρ0]
      have hmul : ((2 - Real.sqrt 2) + 13216 * ρ ^ (-(1 / 3 : ℝ))) * ρ =
          (2 - Real.sqrt 2) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3) := by
        rw [← hrpow_div]; field_simp [hρ0.ne']
      linarith
  have hcmin_ne : (2 : ℝ) - Real.sqrt 2 ≠ 0 := by
    have hlt : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hquot : (4 - Real.sqrt 8) / (2 - Real.sqrt 2) = 2 := by
    rw [sqrt_eight_eq]
    field_simp [hcmin_ne]
    ring
  have hdiv := hmax_tendsto.div hmin_tendsto hcmin_ne
  rw [hquot] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
  exact div_div_div_cancel_right₀ hρ.ne' _ _

theorem tendsto_max_div_min_eRank_omega (F : Type*) [Field F] :
    Tendsto (fun ρ : ℝ =>
        sSup ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) /
        sInf ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega))
      atTop (nhds 2) := by
  simpa only [← range_eRank_eq_image_omega] using tendsto_max_div_min_eRank F

end LatticeDisk.Slope
