import LatticeDisk.Maximisers.Inner
import LatticeDisk.Maximisers.Weyl
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Exact scaling, Pell-type families, and Cesàro mean (`cor:max-scaling`)

Proves Corollary `cor:max-scaling` of `paper/main.tex`:
- (a) `0.08 / √R < diam(𝓜_R) < 6 / √R`.
- (b) `0.016 √(θ_R / R) min(R^(-1/2), 1 - θ_R) < area(𝓜_R) ≤ 48 √(θ_R / R) min(R^(-1/2), 1 - θ_R)`.
- (c) Universal bounds `0.00169 R^(-3/2) < area(𝓜_R) ≤ 48 R^(-1)`, the four infinite Pell-type
  families along which `area(𝓜_R) = Θ(R^(-3/2))`, `liminf R · area(𝓜_R) = 0`, and
  `0 < liminf R^(3/2) · area(𝓜_R) < ∞`.
- (d) Natural density `1 - 2ε` for `θ_R ∈ [ε, 1 - ε]` with `area(𝓜_R) = Θ_ε(1 / R)`, failure of
  any uniform lower bound `c / R` on a density-1 set, and Cesàro mean bounds
  `0.032 / 3 ≤ liminf (1/N) ∑ R · area(𝓜_R) ≤ limsup (1/N) ∑ R · area(𝓜_R) ≤ 32`.
-/

namespace LatticeDisk.Maximisers

open LatticeDisk MeasureTheory Filter Topology

/-! ### Parts (a) and (b) -/

/-- `cor:max-scaling`(a): `0.08 / √R < diam(𝓜_R) < 6 / √R`. -/
theorem max_scaling_a {R : ℕ} (hR : 1 ≤ R) :
    (8 / 100 : ℝ) / Real.sqrt (R : ℝ) < euclidDiam (maxSet R) ∧
    euclidDiam (maxSet R) < 6 / Real.sqrt (R : ℝ) := by
  have hi := max_inner_bounds hR
  have ho := max_outer_a hR
  exact ⟨lt_of_lt_of_le hi.2.2.2 hi.2.2.1, ho.2⟩

/-- `cor:max-scaling`(b):
`0.016 √(θ_R / R) min(R^(-1/2), 1 - θ_R) < area(𝓜_R) ≤ 48 √(θ_R / R) min(R^(-1/2), 1 - θ_R)`. -/
theorem max_scaling_b {R : ℕ} (hR : 1 ≤ R) :
    (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) *
      min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) <
        (volume : Measure (ℝ × ℝ)).real (maxSet R) ∧
    (volume : Measure (ℝ × ℝ)).real (maxSet R) ≤
      48 * Real.sqrt (theta R / (R : ℝ)) *
        min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) := by
  have hi := max_inner_bounds hR
  have ho := max_outer_c hR
  exact ⟨lt_of_lt_of_le hi.2.1 hi.1, ho⟩

/-! ### Part (c): Universal bounds and the four Pell-type families -/

/-- `cor:max-scaling`(c), universal bounds: `0.00169 R^(-3/2) < area(𝓜_R) ≤ 48 R^(-1)`. -/
theorem max_scaling_c_universal {R : ℕ} (hR : 1 ≤ R) :
    (169 / 100000 : ℝ) * (R : ℝ) ^ (-(3 : ℝ) / 2) <
      (volume : Measure (ℝ × ℝ)).real (maxSet R) ∧
    (volume : Measure (ℝ × ℝ)).real (maxSet R) ≤ 48 * (R : ℝ) ^ (-(1 : ℝ)) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hR1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  have hsqrtR_ge1 : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR1
  have hrpow1 : (R : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (R : ℝ) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
      ← Real.sqrt_eq_rpow, one_div]
  have hrpow3 : (R : ℝ) ^ (-(3 : ℝ) / 2) = 1 / ((R : ℝ) * Real.sqrt (R : ℝ)) := by
    rw [show -(3 : ℝ) / 2 = -(1 + (1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
      Real.rpow_add hR_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have hsq2_ub : Real.sqrt 2 < 1415 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1415 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hθ_pos := theta_pos hR
  have hθ_lt := theta_lt_one R
  have hb := max_scaling_b hR
  constructor
  · refine lt_trans ?_ hb.1
    rw [hrpow1, hrpow3]
    rcases le_or_gt (theta R) (1 / 2 : ℝ) with hθ_le | hθ_gt
    · -- `θ_R ≤ 1/2`: `min(1/√R, 1 - θ_R) ≥ 1 / (2 √R)` and `θ_R > 1 / (√2 R)`
      have hmin : 1 / (2 * Real.sqrt (R : ℝ)) ≤ min (1 / Real.sqrt (R : ℝ)) (1 - theta R) := by
        refine le_min ?_ ?_
        · rw [div_le_div_iff₀ (by positivity) hsqrtR_pos]; linarith
        · have : 1 / (2 * Real.sqrt (R : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
          linarith
      have hθ_lb := diophantine_lb_theta hR
      have hsq_lb : (1 / (2 * (R : ℝ))) < Real.sqrt (theta R / (R : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (2 * (R : ℝ)))]
        apply Real.sqrt_lt_sqrt (by positivity)
        rw [div_pow, one_pow, mul_pow]
        have h1 : 1 / (4 * (R : ℝ) ^ 2) < 1 / (Real.sqrt 2 * (R : ℝ) ^ 2) := by
          rw [div_lt_div_iff₀ (by positivity) (by positivity)]
          nlinarith
        have h2 : 1 / (Real.sqrt 2 * (R : ℝ) ^ 2) < theta R / (R : ℝ) := by
          rw [div_lt_div_iff₀ (by positivity) hR_pos]
          have := (div_lt_iff₀ (by positivity : 0 < Real.sqrt 2 * (R : ℝ))).1 hθ_lb
          nlinarith
        linarith
      have hprod : (16 / 1000 : ℝ) * (1 / (2 * (R : ℝ))) * (1 / (2 * Real.sqrt (R : ℝ))) <
          (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) *
            min (1 / Real.sqrt (R : ℝ)) (1 - theta R) := by
        have hpos1 : 0 < 1 / (2 * Real.sqrt (R : ℝ)) := by positivity
        have hpos2 : 0 < (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) := by positivity
        calc (16 / 1000 : ℝ) * (1 / (2 * (R : ℝ))) * (1 / (2 * Real.sqrt (R : ℝ)))
            < (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) * (1 / (2 * Real.sqrt (R : ℝ))) := by
              nlinarith
          _ ≤ (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) *
                min (1 / Real.sqrt (R : ℝ)) (1 - theta R) :=
              mul_le_mul_of_nonneg_left hmin hpos2.le
      have hconst : (169 / 100000 : ℝ) * (1 / ((R : ℝ) * Real.sqrt (R : ℝ))) ≤
          (16 / 1000 : ℝ) * (1 / (2 * (R : ℝ))) * (1 / (2 * Real.sqrt (R : ℝ))) := by
        have heq : (16 / 1000 : ℝ) * (1 / (2 * (R : ℝ))) * (1 / (2 * Real.sqrt (R : ℝ))) =
            (4 / 1000 : ℝ) * (1 / ((R : ℝ) * Real.sqrt (R : ℝ))) := by
          field_simp [hR_pos.ne', hsqrtR_pos.ne']; ring
        rw [heq]
        exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
      linarith
    · -- `θ_R > 1/2`: `√(θ_R / R) > 1 / √(2R)` and `min(1/√R, 1 - θ_R) > 1 / ((4√2 + 1) R)`
      have h1θ_lb := diophantine_lb_one_sub_theta hR
      have hmin : 1 / ((4 * Real.sqrt 2 + 1) * (R : ℝ)) <
          min (1 / Real.sqrt (R : ℝ)) (1 - theta R) := by
        refine lt_min ?_ ?_
        · rw [div_lt_div_iff₀ (by positivity) hsqrtR_pos]
          have hsqR : Real.sqrt (R : ℝ) ≤ (R : ℝ) := by
            have := Real.sq_sqrt hR_pos.le; nlinarith
          have hsq2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
          nlinarith
        · refine lt_of_le_of_lt ?_ h1θ_lb
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
      have hsq_lb : 1 / (Real.sqrt 2 * Real.sqrt (R : ℝ)) < Real.sqrt (theta R / (R : ℝ)) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / (Real.sqrt 2 * Real.sqrt (R : ℝ)))]
        apply Real.sqrt_lt_sqrt (by positivity)
        rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hR_pos.le]
        rw [div_lt_div_iff₀ (by positivity) hR_pos]
        nlinarith
      have hprod : (16 / 1000 : ℝ) * (1 / (Real.sqrt 2 * Real.sqrt (R : ℝ))) *
            (1 / ((4 * Real.sqrt 2 + 1) * (R : ℝ))) <
          (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) *
            min (1 / Real.sqrt (R : ℝ)) (1 - theta R) := by
        have hpos1 : 0 < 1 / ((4 * Real.sqrt 2 + 1) * (R : ℝ)) := by positivity
        have hpos2 : 0 < (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) := by positivity
        calc (16 / 1000 : ℝ) * (1 / (Real.sqrt 2 * Real.sqrt (R : ℝ))) *
              (1 / ((4 * Real.sqrt 2 + 1) * (R : ℝ)))
            < (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) *
                (1 / ((4 * Real.sqrt 2 + 1) * (R : ℝ))) := by nlinarith
          _ < (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) *
                min (1 / Real.sqrt (R : ℝ)) (1 - theta R) :=
              mul_lt_mul_of_pos_left hmin hpos2
      have hconst : (169 / 100000 : ℝ) * (1 / ((R : ℝ) * Real.sqrt (R : ℝ))) <
          (16 / 1000 : ℝ) * (1 / (Real.sqrt 2 * Real.sqrt (R : ℝ))) *
            (1 / ((4 * Real.sqrt 2 + 1) * (R : ℝ))) := by
        have hsq2_eq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have heq : (16 / 1000 : ℝ) * (1 / (Real.sqrt 2 * Real.sqrt (R : ℝ))) *
              (1 / ((4 * Real.sqrt 2 + 1) * (R : ℝ))) =
            ((16 / 1000 : ℝ) / (8 + Real.sqrt 2)) * (1 / ((R : ℝ) * Real.sqrt (R : ℝ))) := by
          field_simp [hR_pos.ne', hsqrtR_pos.ne', (show Real.sqrt 2 ≠ 0 by positivity),
            (show 4 * Real.sqrt 2 + 1 ≠ 0 by positivity), (show 8 + Real.sqrt 2 ≠ 0 by positivity)]
          nlinarith [hsq2_eq]
        rw [heq]
        refine mul_lt_mul_of_pos_right ?_ (by positivity)
        rw [lt_div_iff₀ (by positivity)]
        linarith
      linarith
  · refine le_trans hb.2 ?_
    rw [hrpow1, Real.rpow_neg_one]
    have h1 : Real.sqrt (theta R / (R : ℝ)) ≤ 1 / Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
      apply Real.sqrt_le_sqrt
      exact div_le_div_of_nonneg_right hθ_lt.le hR_pos.le
    have h2 : min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤ 1 / Real.sqrt (R : ℝ) := min_le_left _ _
    have hprod : Real.sqrt (theta R / (R : ℝ)) * min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤
        (1 / Real.sqrt (R : ℝ)) * (1 / Real.sqrt (R : ℝ)) :=
      mul_le_mul h1 h2 (le_min (by positivity) (by linarith)) (by positivity)
    have hsq : (1 / Real.sqrt (R : ℝ)) * (1 / Real.sqrt (R : ℝ)) = (R : ℝ)⁻¹ := by
      rw [one_div_mul_one_div, Real.mul_self_sqrt hR_pos.le, one_div]
    rw [hsq] at hprod
    linarith

/-- Pell-type step `(x, R) ↦ (3x + 8R, x + 3R)`, preserving `x² - 8R²`. -/
def pellStep (p : ℕ × ℕ) : ℕ × ℕ := (3 * p.1 + 8 * p.2, p.1 + 3 * p.2)

private lemma pellStep_inv_pos (p : ℕ × ℕ) (k : ℕ) (h : p.1 ^ 2 = 8 * p.2 ^ 2 + k) :
    (pellStep p).1 ^ 2 = 8 * (pellStep p).2 ^ 2 + k := by
  dsimp only [pellStep]
  nlinarith

private lemma pellStep_inv_neg (p : ℕ × ℕ) (k : ℕ) (h : 8 * p.2 ^ 2 = p.1 ^ 2 + k) :
    8 * (pellStep p).2 ^ 2 = (pellStep p).1 ^ 2 + k := by
  dsimp only [pellStep]
  nlinarith

private lemma pellStep_snd_strictMono (p : ℕ × ℕ) (h : 1 ≤ p.2) : p.2 < (pellStep p).2 := by
  dsimp only [pellStep]; omega

private lemma pell_iter_snd_strictMono (p₀ : ℕ × ℕ) (h : 1 ≤ p₀.2) :
    StrictMono (fun n : ℕ => (pellStep^[n] p₀).2) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [Function.iterate_succ_apply']
  have hge : 1 ≤ (pellStep^[n] p₀).2 := by
    induction n with
    | zero => exact h
    | succ k ih => rw [Function.iterate_succ_apply']; dsimp only [pellStep]; omega
  exact pellStep_snd_strictMono _ hge

/-- Infinite family 1: `Δ_+ = 1` (`x² - 8R² = 1`). -/
theorem pell_family_deltaPlus_one :
    Set.Infinite {R : ℕ | 1 ≤ R ∧ deltaPlus R = 1} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (pellStep^[n] (3, 1)).2) (pell_iter_snd_strictMono (3, 1) le_rfl).injective ?_
  intro n
  have hinv : ∀ k, (pellStep^[k] (3, 1)).1 ^ 2 = 8 * (pellStep^[k] (3, 1)).2 ^ 2 + 1 ∧
      1 ≤ (pellStep^[k] (3, 1)).2 := by
    intro k; induction k with
    | zero => norm_num
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨pellStep_inv_pos _ 1 ih.1, by dsimp only [pellStep]; omega⟩
  obtain ⟨heq, hR1⟩ := hinv n
  set x := (pellStep^[n] (3, 1)).1
  set R := (pellStep^[n] (3, 1)).2
  have hx_ge1 : 1 ≤ x := by nlinarith
  have hm_eq : m R = x - 1 := by
    unfold m
    apply le_antisymm
    · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
      have h1 : (x - 1).succ = x := by omega
      rw [h1]
      have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < (x : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have : 8 * (R : ℝ) ^ 2 + 1 = (x : ℝ) ^ 2 := by exact_mod_cast heq.symm
        linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
        Nat.cast_nonneg (α := ℝ) x]
    · apply Nat.le_floor
      have hsq : ((x - 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Nat.cast_sub hx_ge1]
        have hx2 : 2 ≤ x := by nlinarith
        have hx2' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
        have : (x : ℝ) ^ 2 = 8 * (R : ℝ) ^ 2 + 1 := by exact_mod_cast heq
        push_cast; nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
        Nat.cast_nonneg (α := ℝ) (x - 1)]
  refine ⟨hR1, ?_⟩
  unfold deltaPlus
  rw [hm_eq, show x - 1 + 1 = x by omega, heq]
  omega

/-- Infinite family 2: `Δ_+ = 4` (`y² - 2R² = 1`, i.e. `x² - 8R² = 4` with `x = 2y`). -/
theorem pell_family_deltaPlus_four :
    Set.Infinite {R : ℕ | 1 ≤ R ∧ deltaPlus R = 4} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (pellStep^[n] (6, 2)).2) (pell_iter_snd_strictMono (6, 2) (by omega)).injective ?_
  intro n
  have hinv : ∀ k, (pellStep^[k] (6, 2)).1 ^ 2 = 8 * (pellStep^[k] (6, 2)).2 ^ 2 + 4 ∧
      2 ≤ (pellStep^[k] (6, 2)).2 := by
    intro k; induction k with
    | zero => norm_num
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨pellStep_inv_pos _ 4 ih.1, by dsimp only [pellStep]; omega⟩
  obtain ⟨heq, hR2⟩ := hinv n
  set x := (pellStep^[n] (6, 2)).1
  set R := (pellStep^[n] (6, 2)).2
  have hx6 : 6 ≤ x := by nlinarith
  have hm_eq : m R = x - 1 := by
    unfold m
    apply le_antisymm
    · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
      rw [show (x - 1).succ = x by omega]
      have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < (x : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have : (x : ℝ) ^ 2 = 8 * (R : ℝ) ^ 2 + 4 := by exact_mod_cast heq
        linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
        Nat.cast_nonneg (α := ℝ) x]
    · apply Nat.le_floor
      have hsq : ((x - 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Nat.cast_sub (by omega)]
        have hx6' : (6 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx6
        have : (x : ℝ) ^ 2 = 8 * (R : ℝ) ^ 2 + 4 := by exact_mod_cast heq
        push_cast; nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
        Nat.cast_nonneg (α := ℝ) (x - 1)]
  refine ⟨by omega, ?_⟩
  unfold deltaPlus
  rw [hm_eq, show x - 1 + 1 = x by omega, heq]
  omega

/-- Infinite family 3: `Δ_- = 4` (`2R² - y² = 1`, i.e. `8R² - x² = 4` with `x = 2y`). -/
theorem pell_family_deltaMinus_four :
    Set.Infinite {R : ℕ | 1 ≤ R ∧ deltaMinus R = 4} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (pellStep^[n] (2, 1)).2) (pell_iter_snd_strictMono (2, 1) le_rfl).injective ?_
  intro n
  have hinv : ∀ k, 8 * (pellStep^[k] (2, 1)).2 ^ 2 = (pellStep^[k] (2, 1)).1 ^ 2 + 4 ∧
      1 ≤ (pellStep^[k] (2, 1)).2 := by
    intro k; induction k with
    | zero => norm_num
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨pellStep_inv_neg _ 4 ih.1, by dsimp only [pellStep]; omega⟩
  obtain ⟨heq, hR1⟩ := hinv n
  set x := (pellStep^[n] (2, 1)).1
  set R := (pellStep^[n] (2, 1)).2
  have hx2 : 2 ≤ x := by nlinarith
  have hm_eq : m R = x := by
    unfold m
    apply le_antisymm
    · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
      have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < ((x + 1 : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hx2' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
        have : 8 * (R : ℝ) ^ 2 = (x : ℝ) ^ 2 + 4 := by exact_mod_cast heq
        push_cast; nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
        Nat.cast_nonneg (α := ℝ) (x + 1)]
    · apply Nat.le_floor
      have hsq : (x : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have : 8 * (R : ℝ) ^ 2 = (x : ℝ) ^ 2 + 4 := by exact_mod_cast heq
        linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
        Nat.cast_nonneg (α := ℝ) x]
  refine ⟨hR1, ?_⟩
  unfold deltaMinus
  rw [hm_eq, heq]
  omega

/-- Infinite family 4: `Δ_- = 7` (`8R² - x² = 7`, `R ≥ 2`). -/
theorem pell_family_deltaMinus_seven :
    Set.Infinite {R : ℕ | 2 ≤ R ∧ deltaMinus R = 7} := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => (pellStep^[n] (5, 2)).2) (pell_iter_snd_strictMono (5, 2) (by omega)).injective ?_
  intro n
  have hinv : ∀ k, 8 * (pellStep^[k] (5, 2)).2 ^ 2 = (pellStep^[k] (5, 2)).1 ^ 2 + 7 ∧
      2 ≤ (pellStep^[k] (5, 2)).2 := by
    intro k; induction k with
    | zero => norm_num
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      exact ⟨pellStep_inv_neg _ 7 ih.1, by dsimp only [pellStep]; omega⟩
  obtain ⟨heq, hR2⟩ := hinv n
  set x := (pellStep^[n] (5, 2)).1
  set R := (pellStep^[n] (5, 2)).2
  have hx5 : 5 ≤ x := by nlinarith
  have hm_eq : m R = x := by
    unfold m
    apply le_antisymm
    · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
      have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < ((x + 1 : ℕ) : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hx5' : (5 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx5
        have : 8 * (R : ℝ) ^ 2 = (x : ℝ) ^ 2 + 7 := by exact_mod_cast heq
        push_cast; nlinarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
        Nat.cast_nonneg (α := ℝ) (x + 1)]
    · apply Nat.le_floor
      have hsq : (x : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have : 8 * (R : ℝ) ^ 2 = (x : ℝ) ^ 2 + 7 := by exact_mod_cast heq
        linarith
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
        Nat.cast_nonneg (α := ℝ) x]
  refine ⟨hR2, ?_⟩
  unfold deltaMinus
  rw [hm_eq, heq]
  omega

/-- Equivalence for Pell family 1: for `R ≥ 1`, `Δ_+ = 1 ↔ ∃ x, x² = 8R² + 1`. -/
theorem deltaPlus_eq_one_iff {R : ℕ} (hR : 1 ≤ R) :
    deltaPlus R = 1 ↔ ∃ x : ℕ, x ^ 2 = 8 * R ^ 2 + 1 := by
  constructor
  · intro h
    have hlt := eight_sq_lt_m_succ_sq R
    unfold deltaPlus at h
    exact ⟨m R + 1, by omega⟩
  · rintro ⟨x, hx⟩
    have hx3 : 3 ≤ x := by nlinarith
    have hm_eq : m R = x - 1 := by
      unfold m
      apply le_antisymm
      · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity), show (x - 1).succ = x by omega]
        have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < (x : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have : (x : ℝ) ^ 2 = 8 * (R : ℝ) ^ 2 + 1 := by exact_mod_cast hx
          linarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
          Nat.cast_nonneg (α := ℝ) x]
      · apply Nat.le_floor
        have hsq : ((x - 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Nat.cast_sub (by omega)]
          have hx3' : (3 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx3
          have : (x : ℝ) ^ 2 = 8 * (R : ℝ) ^ 2 + 1 := by exact_mod_cast hx
          push_cast; nlinarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
          Nat.cast_nonneg (α := ℝ) (x - 1)]
    unfold deltaPlus
    rw [hm_eq, show x - 1 + 1 = x by omega, hx]
    omega

/-- Equivalence for Pell family 2: for `R ≥ 1`, `Δ_+ = 4 ↔ ∃ y, y² = 2R² + 1`. -/
theorem deltaPlus_eq_four_iff {R : ℕ} (hR : 1 ≤ R) :
    deltaPlus R = 4 ↔ ∃ y : ℕ, y ^ 2 = 2 * R ^ 2 + 1 := by
  constructor
  · intro h
    have hlt := eight_sq_lt_m_succ_sq R
    unfold deltaPlus at h
    have hsq : (m R + 1) ^ 2 = 8 * R ^ 2 + 4 := by omega
    have hev : (m R + 1) % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (m R + 1) with h0 | h1
      · exact h0
      · exfalso
        have : (m R + 1) ^ 2 % 2 = 1 := by
          rw [Nat.pow_mod, h1]
        omega
    refine ⟨(m R + 1) / 2, ?_⟩
    have h2 : 2 * ((m R + 1) / 2) = m R + 1 := by omega
    nlinarith
  · rintro ⟨y, hy⟩
    have hR2 : 2 ≤ R := by
      by_contra! hlt
      have hR1 : R = 1 := by omega
      subst hR1
      rcases lt_or_ge y 2 with hy1 | hy2 <;> nlinarith
    have hy3 : 3 ≤ y := by nlinarith
    set x : ℕ := 2 * y
    have hx6 : 6 ≤ x := by omega
    have hx : x ^ 2 = 8 * R ^ 2 + 4 := by dsimp only [x]; nlinarith
    have hm_eq : m R = x - 1 := by
      unfold m
      apply le_antisymm
      · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity), show (x - 1).succ = x by omega]
        have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < (x : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have : (x : ℝ) ^ 2 = 8 * (R : ℝ) ^ 2 + 4 := by exact_mod_cast hx
          linarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
          Nat.cast_nonneg (α := ℝ) x]
      · apply Nat.le_floor
        have hsq : ((x - 1 : ℕ) : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num), Nat.cast_sub (by omega)]
          have hx6' : (6 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx6
          have : (x : ℝ) ^ 2 = 8 * (R : ℝ) ^ 2 + 4 := by exact_mod_cast hx
          push_cast; nlinarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
          Nat.cast_nonneg (α := ℝ) (x - 1)]
    unfold deltaPlus
    rw [hm_eq, show x - 1 + 1 = x by omega, hx]
    omega

/-- Equivalence for Pell family 3: for `R ≥ 1`, `Δ_- = 4 ↔ ∃ y, 2R² = y² + 1`. -/
theorem deltaMinus_eq_four_iff {R : ℕ} (hR : 1 ≤ R) :
    deltaMinus R = 4 ↔ ∃ y : ℕ, 2 * R ^ 2 = y ^ 2 + 1 := by
  constructor
  · intro h
    have hlt := m_sq_lt R hR
    unfold deltaMinus at h
    have hsq : 8 * R ^ 2 = (m R) ^ 2 + 4 := by omega
    have hev : m R % 2 = 0 := by
      rcases Nat.mod_two_eq_zero_or_one (m R) with h0 | h1
      · exact h0
      · exfalso
        have : (m R) ^ 2 % 2 = 1 := by rw [Nat.pow_mod, h1]
        omega
    refine ⟨m R / 2, ?_⟩
    have h2 : 2 * (m R / 2) = m R := by omega
    nlinarith
  · rintro ⟨y, hy⟩
    have hy1 : 1 ≤ y := by nlinarith
    set x : ℕ := 2 * y
    have hx2 : 2 ≤ x := by omega
    have hx : 8 * R ^ 2 = x ^ 2 + 4 := by dsimp only [x]; nlinarith
    have hm_eq : m R = x := by
      unfold m
      apply le_antisymm
      · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
        have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < ((x + 1 : ℕ) : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have hx2' : (2 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx2
          have : 8 * (R : ℝ) ^ 2 = (x : ℝ) ^ 2 + 4 := by exact_mod_cast hx
          push_cast; nlinarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
          Nat.cast_nonneg (α := ℝ) (x + 1)]
      · apply Nat.le_floor
        have hsq : (x : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have : 8 * (R : ℝ) ^ 2 = (x : ℝ) ^ 2 + 4 := by exact_mod_cast hx
          linarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
          Nat.cast_nonneg (α := ℝ) x]
    unfold deltaMinus
    rw [hm_eq, hx]
    omega

/-- Equivalence for Pell family 4: for `R ≥ 2`, `Δ_- = 7 ↔ ∃ x, 8R² = x² + 7`. -/
theorem deltaMinus_eq_seven_iff {R : ℕ} (hR : 2 ≤ R) :
    deltaMinus R = 7 ↔ ∃ x : ℕ, 8 * R ^ 2 = x ^ 2 + 7 := by
  constructor
  · intro h
    have hlt := m_sq_lt R (by omega)
    unfold deltaMinus at h
    exact ⟨m R, by omega⟩
  · rintro ⟨x, hx⟩
    have hx5 : 5 ≤ x := by nlinarith
    have hm_eq : m R = x := by
      unfold m
      apply le_antisymm
      · rw [Nat.lt_succ_iff.symm, Nat.floor_lt (by positivity)]
        have hsq : (Real.sqrt 8 * (R : ℝ)) ^ 2 < ((x + 1 : ℕ) : ℝ) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have hx5' : (5 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx5
          have : 8 * (R : ℝ) ^ 2 = (x : ℝ) ^ 2 + 7 := by exact_mod_cast hx
          push_cast; nlinarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
          Nat.cast_nonneg (α := ℝ) (x + 1)]
      · apply Nat.le_floor
        have hsq : (x : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          have : 8 * (R : ℝ) ^ 2 = (x : ℝ) ^ 2 + 7 := by exact_mod_cast hx
          linarith
        nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
          Nat.cast_nonneg (α := ℝ) x]
    unfold deltaMinus
    rw [hm_eq, hx]
    omega

/-- Upper bound `area(𝓜_R) ≤ 64 R^(-3/2)` whenever `Δ_+ ≤ 4` or `Δ_- ≤ 7`. -/
theorem area_le_pell_bound {R : ℕ} (hR : 1 ≤ R)
    (h : deltaPlus R ≤ 4 ∨ deltaMinus R ≤ 7) :
    (volume : Measure (ℝ × ℝ)).real (maxSet R) ≤ 64 * (R : ℝ) ^ (-(3 : ℝ) / 2) := by
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
  have hrpow1 : (R : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (R : ℝ) := by
    rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
      ← Real.sqrt_eq_rpow, one_div]
  have hrpow3 : (R : ℝ) ^ (-(3 : ℝ) / 2) = 1 / ((R : ℝ) * Real.sqrt (R : ℝ)) := by
    rw [show -(3 : ℝ) / 2 = -(1 + (1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
      Real.rpow_add hR_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
  have hb := (max_scaling_b hR).2
  rw [hrpow1] at hb
  rw [hrpow3]
  rcases h with hdp | hdm
  · -- `Δ_+ ≤ 4`: `1 - θ_R ≤ 4 / (2√8 R)` and `√(θ_R / R) ≤ 1 / √R`
    have hdp_le : (deltaPlus R : ℝ) ≤ 4 := by exact_mod_cast hdp
    have h1θ_le : 1 - theta R ≤ 4 / (4 * (R : ℝ)) := by
      have hfac := deltaPlus_cast_eq R
      have hm_gt : Real.sqrt 8 * (R : ℝ) < (m R : ℝ) + 1 := sqrt_eight_mul_lt_m_add_one R
      have hsq8_gt : (2 : ℝ) < Real.sqrt 8 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsum_gt : 4 * (R : ℝ) < (m R : ℝ) + 1 + Real.sqrt 8 * (R : ℝ) := by nlinarith
      have h1θ_pos : 0 < 1 - theta R := by linarith [theta_lt_one R]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hsq_le : Real.sqrt (theta R / (R : ℝ)) ≤ 1 / Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (theta_lt_one R).le hR_pos.le)
    have hmin_le : min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤ 1 / (R : ℝ) := by
      refine le_trans (min_le_right _ _) ?_
      have : 4 / (4 * (R : ℝ)) = 1 / (R : ℝ) := by field_simp [hR_pos.ne']
      linarith
    have hprod : Real.sqrt (theta R / (R : ℝ)) * min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤
        (1 / Real.sqrt (R : ℝ)) * (1 / (R : ℝ)) :=
      mul_le_mul hsq_le hmin_le (le_min (by positivity) (by linarith [theta_lt_one R])) (by positivity)
    have heq : (1 / Real.sqrt (R : ℝ)) * (1 / (R : ℝ)) = 1 / ((R : ℝ) * Real.sqrt (R : ℝ)) := by ring
    rw [heq] at hprod
    nlinarith [show (0 : ℝ) < 1 / ((R : ℝ) * Real.sqrt (R : ℝ)) by positivity]
  · -- `Δ_- ≤ 7`: `θ_R ≤ 7 / (4 R)` and `min(...) ≤ 1 / √R`
    have hdm_le : (deltaMinus R : ℝ) ≤ 7 := by exact_mod_cast hdm
    have hθ_le : theta R ≤ 7 / (4 * (R : ℝ)) := by
      have hfac := deltaMinus_cast_eq hR
      have hm_ge : (2 * (R : ℝ)) ≤ (m R : ℝ) := by exact_mod_cast two_mul_le_m R
      have hsq8_gt : (2 : ℝ) < Real.sqrt 8 := by
        rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      have hsum_gt : 4 * (R : ℝ) < Real.sqrt 8 * (R : ℝ) + (m R : ℝ) := by nlinarith
      have hθ_pos := theta_pos hR
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hsq_le : Real.sqrt (theta R / (R : ℝ)) ≤ (4 / 3 : ℝ) / (R : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ (4 / 3 : ℝ) / (R : ℝ))]
      apply Real.sqrt_le_sqrt
      rw [div_pow]
      have h1 : theta R / (R : ℝ) ≤ 7 / (4 * (R : ℝ) ^ 2) := by
        rw [div_le_div_iff₀ hR_pos (by positivity)]
        have := (le_div_iff₀ (by positivity : 0 < 4 * (R : ℝ))).1 hθ_le
        nlinarith
      have h2 : 7 / (4 * (R : ℝ) ^ 2) ≤ (4 / 3 : ℝ) ^ 2 / (R : ℝ) ^ 2 := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
    have hmin_le : min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤ 1 / Real.sqrt (R : ℝ) := min_le_left _ _
    have hprod : Real.sqrt (theta R / (R : ℝ)) * min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤
        ((4 / 3 : ℝ) / (R : ℝ)) * (1 / Real.sqrt (R : ℝ)) :=
      mul_le_mul hsq_le hmin_le (le_min (by positivity) (by linarith [theta_lt_one R])) (by positivity)
    have heq : 48 * (((4 / 3 : ℝ) / (R : ℝ)) * (1 / Real.sqrt (R : ℝ))) =
        64 * (1 / ((R : ℝ) * Real.sqrt (R : ℝ))) := by ring
    linarith

/-- `cor:max-scaling`(c), `liminf R · area(𝓜_R) = 0` and `0 < liminf R^(3/2) · area(𝓜_R) ≤ 64`. -/
theorem max_scaling_c_liminf :
    Filter.liminf (fun R : ℕ => (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R)) atTop = 0 ∧
    (169 / 100000 : ℝ) ≤
      Filter.liminf (fun R : ℕ => (R : ℝ) ^ ((3 : ℝ) / 2) *
        (volume : Measure (ℝ × ℝ)).real (maxSet R)) atTop ∧
    Filter.liminf (fun R : ℕ => (R : ℝ) ^ ((3 : ℝ) / 2) *
      (volume : Measure (ℝ × ℝ)).real (maxSet R)) atTop ≤ 64 := by
  have hfreq : ∃ᶠ R : ℕ in atTop, 1 ≤ R ∧ deltaPlus R = 1 := by
    rw [Filter.frequently_atTop]
    intro N
    have hst := pell_iter_snd_strictMono (3, 1) le_rfl
    have hgeN : N ≤ (pellStep^[N] (3, 1)).2 := hst.id_le N
    have hinv : ∀ k, (pellStep^[k] (3, 1)).1 ^ 2 = 8 * (pellStep^[k] (3, 1)).2 ^ 2 + 1 ∧
        1 ≤ (pellStep^[k] (3, 1)).2 := by
      intro k; induction k with
      | zero => norm_num
      | succ j ih =>
        rw [Function.iterate_succ_apply']
        exact ⟨pellStep_inv_pos _ 1 ih.1, by dsimp only [pellStep]; omega⟩
    obtain ⟨heq, hR1⟩ := hinv N
    exact ⟨(pellStep^[N] (3, 1)).2, hgeN, hR1, (deltaPlus_eq_one_iff hR1).2 ⟨_, heq⟩⟩
  -- 1. `liminf (R * area(M_R)) = 0`
  have hbd_lo1 : IsBoundedUnder (· ≥ ·) atTop
      (fun R : ℕ => (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R)) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun _ =>
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)⟩
  have hbd_hi1 : IsBoundedUnder (· ≤ ·) atTop
      (fun R : ℕ => (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R)) := by
    refine ⟨48, eventually_map.2 ?_⟩
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hle := (max_scaling_c_universal hR).2
    rw [Real.rpow_neg_one] at hle
    have := mul_le_mul_of_nonneg_left hle hR_pos.le
    have hmul : (R : ℝ) * (48 * (R : ℝ)⁻¹) = 48 := by field_simp [hR_pos.ne']
    linarith
  have hlim1 : Filter.liminf (fun R : ℕ => (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R)) atTop = 0 := by
    apply le_antisymm
    · refine le_of_forall_pos_le_add fun ε hε => ?_
      rw [zero_add]
      refine Filter.liminf_le_of_frequently_le ?_ hbd_lo1
      have hN : ∃ N : ℕ, 64 / Real.sqrt (N : ℝ) ≤ ε ∧ 1 ≤ N := by
        obtain ⟨N, hN⟩ := exists_nat_gt ((64 / ε) ^ 2 + 1)
        refine ⟨N, ?_, ?_⟩
        · have hN_pos : (0 : ℝ) < (N : ℝ) := by
            have : (0 : ℝ) ≤ (64 / ε) ^ 2 := sq_nonneg _
            linarith
          have hsq : 64 / ε < Real.sqrt (N : ℝ) := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ 64 / ε)]
            exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
          rw [div_le_iff₀ (Real.sqrt_pos.2 hN_pos)]
          have := (div_lt_iff₀ hε).1 hsq
          linarith
        · have : (1 : ℝ) < (N : ℝ) := by nlinarith [sq_nonneg (64 / ε)]
          exact_mod_cast this.le
      obtain ⟨N, hN_le, hN1⟩ := hN
      refine (hfreq.and_eventually (eventually_ge_atTop N)).mono fun R ⟨⟨hR1, hdp⟩, hRN⟩ => ?_
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
      have hle := area_le_pell_bound hR1 (Or.inl (by omega))
      have hrpow3 : (R : ℝ) ^ (-(3 : ℝ) / 2) = 1 / ((R : ℝ) * Real.sqrt (R : ℝ)) := by
        rw [show -(3 : ℝ) / 2 = -(1 + (1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
          Real.rpow_add hR_pos, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
      rw [hrpow3] at hle
      have hmul : (R : ℝ) * (64 * (1 / ((R : ℝ) * Real.sqrt (R : ℝ)))) = 64 / Real.sqrt (R : ℝ) := by
        field_simp [hR_pos.ne', hsqrtR_pos.ne']
      have hmono : 64 / Real.sqrt (R : ℝ) ≤ 64 / Real.sqrt (N : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num) (Real.sqrt_pos.2 (by exact_mod_cast hN1))
        exact Real.sqrt_le_sqrt (by exact_mod_cast hRN)
      calc (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R)
          ≤ (R : ℝ) * (64 * (1 / ((R : ℝ) * Real.sqrt (R : ℝ)))) :=
            mul_le_mul_of_nonneg_left hle hR_pos.le
        _ = 64 / Real.sqrt (R : ℝ) := hmul
        _ ≤ ε := le_trans hmono hN_le
    · exact Filter.le_liminf_of_le hbd_hi1.isCoboundedUnder_ge (Eventually.of_forall fun _ =>
        mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  -- 2. `0.00169 ≤ liminf (R^(3/2) * area(M_R)) ≤ 64`
  have hbd_lo2 : IsBoundedUnder (· ≥ ·) atTop
      (fun R : ℕ => (R : ℝ) ^ ((3 : ℝ) / 2) * (volume : Measure (ℝ × ℝ)).real (maxSet R)) :=
    ⟨0, eventually_map.2 (Eventually.of_forall fun _ =>
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) ENNReal.toReal_nonneg)⟩
  have hcb_lo2 : IsCoboundedUnder (· ≥ ·) atTop
      (fun R : ℕ => (R : ℝ) ^ ((3 : ℝ) / 2) * (volume : Measure (ℝ × ℝ)).real (maxSet R)) := by
    refine ⟨64, ?_⟩
    intro a ha
    have h1 := hfreq.and_eventually ha
    obtain ⟨R, ⟨hR1, hdp⟩, hRa⟩ := h1.exists
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    have hle := area_le_pell_bound hR1 (Or.inl (by omega))
    have hmul : (R : ℝ) ^ ((3 : ℝ) / 2) * (volume : Measure (ℝ × ℝ)).real (maxSet R) ≤ 64 := by
      have hcancel : (R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
        rw [← Real.rpow_add hR_pos]; norm_num
      calc (R : ℝ) ^ ((3 : ℝ) / 2) * (volume : Measure (ℝ × ℝ)).real (maxSet R)
          ≤ (R : ℝ) ^ ((3 : ℝ) / 2) * (64 * (R : ℝ) ^ (-(3 : ℝ) / 2)) :=
            mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hR_pos.le _)
        _ = 64 := by linarith [show (R : ℝ) ^ ((3 : ℝ) / 2) * (64 * (R : ℝ) ^ (-(3 : ℝ) / 2)) =
            64 * ((R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ (-(3 : ℝ) / 2)) by ring]
    exact le_trans hRa hmul
  refine ⟨hlim1, ?_, ?_⟩
  · refine Filter.le_liminf_of_le hcb_lo2 ?_
    filter_upwards [eventually_ge_atTop 1] with R hR
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hlo := (max_scaling_c_universal hR).1
    have hcancel : (R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hlo.le (Real.rpow_nonneg hR_pos.le ((3 : ℝ) / 2))
    linarith [show (R : ℝ) ^ ((3 : ℝ) / 2) * ((169 / 100000 : ℝ) * (R : ℝ) ^ (-(3 : ℝ) / 2)) =
      (169 / 100000 : ℝ) * ((R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ (-(3 : ℝ) / 2)) by ring]
  · refine Filter.liminf_le_of_frequently_le ?_ hbd_lo2
    refine hfreq.mono fun R ⟨hR1, hdp⟩ => ?_
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
    have hle := area_le_pell_bound hR1 (Or.inl (by omega))
    have hcancel : (R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ (-(3 : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add hR_pos]; norm_num
    have hmul := mul_le_mul_of_nonneg_left hle (Real.rpow_nonneg hR_pos.le ((3 : ℝ) / 2))
    linarith [show (R : ℝ) ^ ((3 : ℝ) / 2) * (64 * (R : ℝ) ^ (-(3 : ℝ) / 2)) =
      64 * ((R : ℝ) ^ ((3 : ℝ) / 2) * (R : ℝ) ^ (-(3 : ℝ) / 2)) by ring]

/-! ### Part (d): Natural density, failure of density-1 `Ω(1/R)`, and Cesàro mean -/

/-- `cor:max-scaling`(d), part 1: for `ε ∈ (0, 1/2)`, `{R ≥ 1 | θ_R ∈ [ε, 1 - ε]}` has natural
density `1 - 2ε`, and satisfies `area(𝓜_R) = Θ_ε(1 / R)`. -/
theorem max_scaling_d_density {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun R => theta R ∈ Set.Icc ε (1 - ε))).card : ℝ) / (N : ℝ))
      atTop (nhds (1 - 2 * ε)) ∧
    (∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ R : ℕ, 1 ≤ R → theta R ∈ Set.Icc ε (1 - ε) →
        c₁ / (R : ℝ) ≤ (volume : Measure (ℝ × ℝ)).real (maxSet R) ∧
        (volume : Measure (ℝ × ℝ)).real (maxSet R) ≤ c₂ / (R : ℝ)) := by
  constructor
  · have h := Weyl.weyl_density_Icc Weyl.irrational_sqrt_eight
      (a := ε) (b := 1 - ε) hε0.le (by linarith) (by linarith)
    have hlim : (1 - ε) - ε = 1 - 2 * ε := by ring
    rw [hlim] at h
    refine h.congr fun N => ?_
    have hfilt : (Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * Real.sqrt 8) ∈ Set.Icc ε (1 - ε)) =
        (Finset.Icc 1 N).filter (fun R => theta R ∈ Set.Icc ε (1 - ε)) := by
      ext R
      simp only [Finset.mem_filter, theta_eq_fract, mul_comm]
    rw [hfilt]
  · refine ⟨(16 / 1000 : ℝ) * ε * Real.sqrt ε, 48, by positivity, by norm_num, fun R hR hθ => ?_⟩
    have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
    have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
    have hsqrtR_ge1 : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hR)
    have hb := max_scaling_b hR
    have hrpow1 : (R : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (R : ℝ) := by
      rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
        ← Real.sqrt_eq_rpow, one_div]
    constructor
    · refine le_trans ?_ hb.1.le
      rw [hrpow1]
      have hsq : Real.sqrt ε / Real.sqrt (R : ℝ) ≤ Real.sqrt (theta R / (R : ℝ)) := by
        rw [← Real.sqrt_div hε0.le]
        exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hθ.1 hR_pos.le)
      have hmin : ε / Real.sqrt (R : ℝ) ≤ min (1 / Real.sqrt (R : ℝ)) (1 - theta R) := by
        refine le_min ?_ ?_
        · exact div_le_div_of_nonneg_right (by linarith) hsqrtR_pos.le
        · have : ε / Real.sqrt (R : ℝ) ≤ ε := div_le_self hε0.le hsqrtR_ge1
          linarith [hθ.2]
      have hprod : (Real.sqrt ε / Real.sqrt (R : ℝ)) * (ε / Real.sqrt (R : ℝ)) ≤
          Real.sqrt (theta R / (R : ℝ)) * min (1 / Real.sqrt (R : ℝ)) (1 - theta R) :=
        mul_le_mul hsq hmin (by positivity) (Real.sqrt_nonneg _)
      have heq : (16 / 1000 : ℝ) * ((Real.sqrt ε / Real.sqrt (R : ℝ)) * (ε / Real.sqrt (R : ℝ))) =
          (16 / 1000 : ℝ) * ε * Real.sqrt ε / (R : ℝ) := by
        have hsqR : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) :=
          Real.mul_self_sqrt hR_pos.le
        field_simp [hR_pos.ne', hsqrtR_pos.ne']
        nlinarith [hsqR]
      linarith [mul_le_mul_of_nonneg_left hprod (by norm_num : (0 : ℝ) ≤ 16 / 1000)]
    · have hu := (max_scaling_c_universal hR).2
      rw [Real.rpow_neg_one, ← div_eq_mul_inv] at hu
      exact hu

/-- `cor:max-scaling`(d), part 2: no single constant `c > 0` gives `area(𝓜_R) ≥ c / R` on a
density-one set of radii. -/
theorem max_scaling_d_no_density_one {c : ℝ} (hc : 0 < c) {S : Set ℕ} [DecidablePred (· ∈ S)]
    (hS : ∀ R ∈ S, 1 ≤ R → c / (R : ℝ) ≤ (volume : Measure (ℝ × ℝ)).real (maxSet R)) :
    ¬ Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / (N : ℝ))
        atTop (nhds 1) := by
  intro hdens
  set η : ℝ := min (1 / 2) ((c / 96) ^ 2)
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_le1 : η ≤ 1 := le_trans (min_le_left _ _) (by norm_num)
  have hsmall := Weyl.weyl_density_Ioo Weyl.irrational_sqrt_eight
    (a := 0) (b := η) le_rfl hη_pos.le hη_le1
  rw [sub_zero] at hsmall
  have hdisj : ∀ N : ℕ,
      (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / (N : ℝ) +
      (((Finset.Icc 1 N).filter (fun R : ℕ => Int.fract ((R : ℝ) * Real.sqrt 8) ∈ Set.Ioo 0 η)).card : ℝ) /
        (N : ℝ) ≤ 1 := by
    intro N
    by_cases hN : N = 0
    · subst hN; simp
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      rw [← add_div, div_le_one hN_pos]
      have hd : Disjoint ((Finset.Icc 1 N).filter (· ∈ S))
          ((Finset.Icc 1 N).filter (fun R : ℕ => Int.fract ((R : ℝ) * Real.sqrt 8) ∈ Set.Ioo 0 η)) := by
        rw [Finset.disjoint_filter]
        intro R hR hRS hRη
        have hR1 : 1 ≤ R := (Finset.mem_Icc.1 hR).1
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
        have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
        have hθ_lt : theta R < η := by
          rw [theta_eq_fract, mul_comm]; exact hRη.2
        have hle := (max_scaling_b hR1).2
        have hrpow1 : (R : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (R : ℝ) := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
            ← Real.sqrt_eq_rpow, one_div]
        rw [hrpow1] at hle
        have hsq_η : Real.sqrt η ≤ c / 96 := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ c / 96)]
          exact Real.sqrt_le_sqrt (min_le_right _ _)
        have hsq_lt : Real.sqrt (theta R / (R : ℝ)) < Real.sqrt η / Real.sqrt (R : ℝ) := by
          rw [← Real.sqrt_div hη_pos.le]
          exact Real.sqrt_lt_sqrt (div_nonneg (theta_pos hR1).le hR_pos.le)
            (div_lt_div_of_pos_right hθ_lt hR_pos)
        have hmin_le : min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤ 1 / Real.sqrt (R : ℝ) :=
          min_le_left _ _
        have harea_lt : (volume : Measure (ℝ × ℝ)).real (maxSet R) < c / (R : ℝ) := by
          have h1 : 48 * Real.sqrt (theta R / (R : ℝ)) *
              min (1 / Real.sqrt (R : ℝ)) (1 - theta R) <
              48 * (Real.sqrt η / Real.sqrt (R : ℝ)) * (1 / Real.sqrt (R : ℝ)) := by
            have hpos : 0 < 1 / Real.sqrt (R : ℝ) := by positivity
            calc 48 * Real.sqrt (theta R / (R : ℝ)) * min (1 / Real.sqrt (R : ℝ)) (1 - theta R)
                ≤ 48 * Real.sqrt (theta R / (R : ℝ)) * (1 / Real.sqrt (R : ℝ)) := by
                  have : 0 ≤ 48 * Real.sqrt (theta R / (R : ℝ)) := by positivity
                  exact mul_le_mul_of_nonneg_left hmin_le this
              _ < 48 * (Real.sqrt η / Real.sqrt (R : ℝ)) * (1 / Real.sqrt (R : ℝ)) := by
                  nlinarith
          have h2 : 48 * (Real.sqrt η / Real.sqrt (R : ℝ)) * (1 / Real.sqrt (R : ℝ)) =
              48 * Real.sqrt η / (R : ℝ) := by
            have hsqR : Real.sqrt (R : ℝ) * Real.sqrt (R : ℝ) = (R : ℝ) :=
              Real.mul_self_sqrt hR_pos.le
            field_simp [hR_pos.ne', hsqrtR_pos.ne']
            nlinarith [hsqR]
          have h3 : 48 * Real.sqrt η / (R : ℝ) ≤ (c / 2) / (R : ℝ) := by
            apply div_le_div_of_nonneg_right _ hR_pos.le
            linarith
          have h4 : (c / 2) / (R : ℝ) < c / (R : ℝ) :=
            div_lt_div_of_pos_right (by linarith) hR_pos
          linarith
        linarith [hS R hRS hR1]
      have hcard_le : ((Finset.Icc 1 N).filter (· ∈ S)).card +
          ((Finset.Icc 1 N).filter (fun R : ℕ => Int.fract ((R : ℝ) * Real.sqrt 8) ∈ Set.Ioo 0 η)).card ≤
          (Finset.Icc 1 N).card := by
        rw [← Finset.card_union_of_disjoint hd]
        exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _)
          (Finset.filter_subset _ _))
      have hIcc : (Finset.Icc 1 N).card = N := by simp
      rw [hIcc] at hcard_le
      exact_mod_cast hcard_le
  have hsum := hdens.add hsmall
  have hle1 : 1 + η ≤ 1 := le_of_tendsto hsum (Eventually.of_forall hdisj)
  linarith

private lemma integral_sqrt_zero_one : ∫ t in (0 : ℝ)..1, Real.sqrt t = 2 / 3 := by
  have heq : (fun t : ℝ => Real.sqrt t) = (fun t : ℝ => t ^ ((1 : ℝ) / 2)) := by
    ext t; exact Real.sqrt_eq_rpow t
  rw [heq, integral_rpow (Or.inl (by norm_num)), Real.one_rpow, Real.zero_rpow (by norm_num)]
  norm_num

/-- `cor:max-scaling`(d), part 3: Cesàro mean bounds
`0.032 / 3 ≤ liminf (1/N) ∑_{R=1}^N R · area(𝓜_R) ≤ limsup (1/N) ∑_{R=1}^N R · area(𝓜_R) ≤ 32`. -/
theorem max_scaling_d_cesaro :
    (32 / 1000 : ℝ) / 3 ≤
      Filter.liminf (fun N : ℕ =>
        (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R))
        atTop ∧
    Filter.liminf (fun N : ℕ =>
        (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R))
        atTop ≤
      Filter.limsup (fun N : ℕ =>
        (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R))
        atTop ∧
    Filter.limsup (fun N : ℕ =>
        (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R))
        atTop ≤ 32 := by
  let u : ℕ → ℝ := fun N =>
    (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R)
  have hu_nonneg : ∀ N, 0 ≤ u N := fun N =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg)
  have hu_le48 : ∀ N, u N ≤ 48 := by
    intro N
    by_cases hN : N = 0
    · subst hN; simp [u]
    · have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
      have hterm : ∀ R ∈ Finset.Icc 1 N,
          (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R) ≤ 48 := by
        intro R hR
        have hR1 : 1 ≤ R := (Finset.mem_Icc.1 hR).1
        have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
        have hle := (max_scaling_c_universal hR1).2
        rw [Real.rpow_neg_one] at hle
        have := mul_le_mul_of_nonneg_left hle hR_pos.le
        have hmul : (R : ℝ) * (48 * (R : ℝ)⁻¹) = 48 := by field_simp [hR_pos.ne']
        linarith
      calc u N ≤ (1 / (N : ℝ)) * ∑ _R ∈ Finset.Icc 1 N, (48 : ℝ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) (by positivity)
        _ = 48 := by
            simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
            field_simp [hN_pos.ne']
  have hbd_lo : IsBoundedUnder (· ≥ ·) atTop u := ⟨0, eventually_map.2 (Eventually.of_forall hu_nonneg)⟩
  have hbd_hi : IsBoundedUnder (· ≤ ·) atTop u := ⟨48, eventually_map.2 (Eventually.of_forall hu_le48)⟩
  -- Upper bound: `u N ≤ (1/N) ∑ 48 √(θ_R) → 32`
  have hupper : Filter.limsup u atTop ≤ 32 := by
    let v : ℕ → ℝ := fun N =>
      (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, 48 * Real.sqrt (Int.fract ((R : ℝ) * Real.sqrt 8))
    have hv_tend : Tendsto v atTop (nhds 32) := by
      have h := Weyl.weyl_tendsto_continuousOn_Icc Weyl.irrational_sqrt_eight
        (f := fun t => 48 * Real.sqrt t) (by fun_prop)
      have hint : ∫ t in (0 : ℝ)..1, 48 * Real.sqrt t = 32 := by
        rw [intervalIntegral.integral_const_mul, integral_sqrt_zero_one]; norm_num
      rwa [hint] at h
    have huv : ∀ N, u N ≤ v N := by
      intro N
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun R hR => ?_) (by positivity)
      have hR1 : 1 ≤ R := (Finset.mem_Icc.1 hR).1
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
      have hb := (max_scaling_b hR1).2
      have hrpow1 : (R : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (R : ℝ) := by
        rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
          ← Real.sqrt_eq_rpow, one_div]
      rw [hrpow1] at hb
      have hmin : min (1 / Real.sqrt (R : ℝ)) (1 - theta R) ≤ 1 / Real.sqrt (R : ℝ) :=
        min_le_left _ _
      have h1 : (R : ℝ) * (48 * Real.sqrt (theta R / (R : ℝ)) *
          min (1 / Real.sqrt (R : ℝ)) (1 - theta R)) ≤
          48 * Real.sqrt (theta R) := by
        have hdiv : Real.sqrt (theta R / (R : ℝ)) = Real.sqrt (theta R) / Real.sqrt (R : ℝ) :=
          Real.sqrt_div (theta_pos hR1).le _
        have hstep : (R : ℝ) * (48 * Real.sqrt (theta R / (R : ℝ)) *
            min (1 / Real.sqrt (R : ℝ)) (1 - theta R)) ≤
            (R : ℝ) * (48 * (Real.sqrt (theta R) / Real.sqrt (R : ℝ)) *
              (1 / Real.sqrt (R : ℝ))) := by
          rw [hdiv]
          have hpos : 0 ≤ (R : ℝ) * (48 * (Real.sqrt (theta R) / Real.sqrt (R : ℝ))) := by positivity
          nlinarith
        have hcancel : (R : ℝ) * (48 * (Real.sqrt (theta R) / Real.sqrt (R : ℝ)) *
            (1 / Real.sqrt (R : ℝ))) = 48 * Real.sqrt (theta R) := by
          have hsqR : Real.sqrt (R : ℝ) ^ 2 = (R : ℝ) := Real.sq_sqrt hR_pos.le
          field_simp [hR_pos.ne', hsqrtR_pos.ne']
          rw [hsqR]
          ring
        linarith
      have hfr : theta R = Int.fract ((R : ℝ) * Real.sqrt 8) := by rw [theta_eq_fract, mul_comm]
      rw [← hfr]
      exact le_trans (mul_le_mul_of_nonneg_left hb hR_pos.le) h1
    rw [← hv_tend.limsup_eq]
    exact Filter.limsup_le_limsup (Eventually.of_forall huv) hbd_lo.isCoboundedUnder_le
      hv_tend.isBoundedUnder_le
  -- Lower bound: truncate to `θ_R ≤ 1 - δ` and let `δ → 0⁺`
  have hlower : (32 / 1000 : ℝ) / 3 ≤ Filter.liminf u atTop := by
    suffices hδ : ∀ δ : ℝ, 0 < δ → δ < 1 / 4 →
        (32 / 1000 : ℝ) / 3 * (1 - 2 * δ) ^ ((3 : ℝ) / 2) ≤ Filter.liminf u atTop by
      have htend : Tendsto (fun n : ℕ =>
          (32 / 1000 : ℝ) / 3 * (1 - 2 * (1 / (5 * ((n : ℝ) + 1)))) ^ ((3 : ℝ) / 2))
          atTop (nhds ((32 / 1000 : ℝ) / 3)) := by
        have h0 : Tendsto (fun n : ℕ => 1 / (5 * ((n : ℝ) + 1))) atTop (nhds 0) := by
          have h1 : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (nhds 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right atTop (1 : ℝ) tendsto_natCast_atTop_atTop)
          have h2 := h1.const_mul (1 / 5 : ℝ)
          simp only [mul_zero] at h2
          refine h2.congr fun n => ?_
          field_simp
        have hbase : Tendsto (fun n : ℕ => 1 - 2 * (1 / (5 * ((n : ℝ) + 1)))) atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub (h0.const_mul 2)
        have hpow : Tendsto (fun n : ℕ => (1 - 2 * (1 / (5 * ((n : ℝ) + 1)))) ^ ((3 : ℝ) / 2))
            atTop (nhds ((1 : ℝ) ^ ((3 : ℝ) / 2))) :=
          (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl (by norm_num))).tendsto.comp hbase
        simpa using hpow.const_mul ((32 / 1000 : ℝ) / 3)
      refine le_of_tendsto htend (Eventually.of_forall fun n => ?_)
      refine hδ (1 / (5 * ((n : ℝ) + 1))) (by positivity) ?_
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    intro δ hδ0 hδ1
    let g : ℝ → ℝ := fun t => (16 / 1000 : ℝ) * Real.sqrt t * max 0 (min 1 ((1 - δ - t) / δ))
    have hg_cont : ContinuousOn g (Set.Icc 0 1) := by dsimp only [g]; fun_prop
    have hg_nonneg : ∀ t, 0 ≤ g t := fun t => by
      dsimp only [g]; exact mul_nonneg (by positivity) (le_max_left _ _)
    have hg_le_16 : ∀ t ∈ Set.Icc (0 : ℝ) 1, g t ≤ 16 / 1000 := by
      intro t ht
      dsimp only [g]
      have hsq1 : Real.sqrt t ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt ht.2
      have hmax1 : max 0 (min 1 ((1 - δ - t) / δ)) ≤ 1 := max_le (by norm_num) (min_le_left _ _)
      nlinarith [Real.sqrt_nonneg t, le_max_left (0 : ℝ) (min 1 ((1 - δ - t) / δ))]
    set R₀ : ℕ := Nat.ceil (δ⁻¹ ^ 2) + 1
    have hR₀_inv : ∀ R : ℕ, R₀ ≤ R → 1 / Real.sqrt (R : ℝ) ≤ δ := by
      intro R hR
      have hR_ge : δ⁻¹ ^ 2 ≤ (R : ℝ) := by
        have h1 : δ⁻¹ ^ 2 ≤ (Nat.ceil (δ⁻¹ ^ 2) : ℝ) := Nat.le_ceil _
        have h2 : (Nat.ceil (δ⁻¹ ^ 2) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show Nat.ceil (δ⁻¹ ^ 2) ≤ R by omega)
        linarith
      have hR_pos : (0 : ℝ) < (R : ℝ) := by
        have : 0 < δ⁻¹ ^ 2 := by positivity
        linarith
      have hsq : δ⁻¹ ≤ Real.sqrt (R : ℝ) := by
        rw [← Real.sqrt_sq (by positivity : 0 ≤ δ⁻¹)]
        exact Real.sqrt_le_sqrt hR_ge
      rw [div_le_iff₀ (Real.sqrt_pos.2 hR_pos)]
      have := mul_le_mul_of_nonneg_left hsq hδ0.le
      rw [mul_inv_cancel₀ hδ0.ne'] at this
      linarith
    have hpt : ∀ R : ℕ, R₀ ≤ R →
        g (Int.fract ((R : ℝ) * Real.sqrt 8)) ≤
          (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R) := by
      intro R hR
      have hR1 : 1 ≤ R := by omega
      have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR1
      have hsqrtR_pos : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hR_pos
      have hfr : Int.fract ((R : ℝ) * Real.sqrt 8) = theta R := by rw [theta_eq_fract, mul_comm]
      rw [hfr]
      by_cases hθ : theta R ≤ 1 - δ
      · have hmin : 1 / Real.sqrt (R : ℝ) ≤ min (1 / Real.sqrt (R : ℝ)) (1 - theta R) :=
          le_min le_rfl (le_trans (hR₀_inv R hR) (by linarith))
        have hb := (max_scaling_b hR1).1
        have hrpow1 : (R : ℝ) ^ (-(1 : ℝ) / 2) = 1 / Real.sqrt (R : ℝ) := by
          rw [show -(1 : ℝ) / 2 = -((1 : ℝ) / 2) by ring, Real.rpow_neg hR_pos.le,
            ← Real.sqrt_eq_rpow, one_div]
        rw [hrpow1] at hb
        have hdiv : Real.sqrt (theta R / (R : ℝ)) = Real.sqrt (theta R) / Real.sqrt (R : ℝ) :=
          Real.sqrt_div (theta_pos hR1).le _
        have hcancel : (R : ℝ) * ((16 / 1000 : ℝ) * (Real.sqrt (theta R) / Real.sqrt (R : ℝ)) *
            (1 / Real.sqrt (R : ℝ))) = (16 / 1000 : ℝ) * Real.sqrt (theta R) := by
          have hsqR : Real.sqrt (R : ℝ) ^ 2 = (R : ℝ) := Real.sq_sqrt hR_pos.le
          field_simp [hR_pos.ne', hsqrtR_pos.ne']
          rw [hsqR]
          ring
        have hmax1 : max 0 (min 1 ((1 - δ - theta R) / δ)) ≤ 1 :=
          max_le (by norm_num) (min_le_left _ _)
        have hg_le : g (theta R) ≤ (16 / 1000 : ℝ) * Real.sqrt (theta R) := by
          dsimp only [g]
          have : 0 ≤ (16 / 1000 : ℝ) * Real.sqrt (theta R) := by positivity
          nlinarith
        have hpos : 0 ≤ (R : ℝ) * ((16 / 1000 : ℝ) * (Real.sqrt (theta R) / Real.sqrt (R : ℝ))) := by
          positivity
        have h1 : (16 / 1000 : ℝ) * Real.sqrt (theta R) ≤
            (R : ℝ) * ((16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) *
              min (1 / Real.sqrt (R : ℝ)) (1 - theta R)) := by
          rw [hdiv, ← hcancel]; nlinarith
        have h2 := mul_le_mul_of_nonneg_left hb.le hR_pos.le
        linarith
      · push Not at hθ
        have hg0 : g (theta R) = 0 := by
          dsimp only [g]
          have hneg : (1 - δ - theta R) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ0.le
          rw [max_eq_left (le_trans (min_le_right _ _) hneg), mul_zero]
        rw [hg0]
        exact mul_nonneg hR_pos.le ENNReal.toReal_nonneg
    -- Compare Cesàro average of `g` with `u` up to `O(R₀ / N)`
    let w : ℕ → ℝ := fun N =>
      (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, g (Int.fract ((R : ℝ) * Real.sqrt 8)) -
        ((R₀ : ℝ) * (16 / 1000 : ℝ)) / (N : ℝ)
    have hwu : ∀ N : ℕ, 1 ≤ N → w N ≤ u N := by
      intro N hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      dsimp only [w, u]
      have hsum : ∑ R ∈ Finset.Icc 1 N, g (Int.fract ((R : ℝ) * Real.sqrt 8)) -
          (R₀ : ℝ) * (16 / 1000 : ℝ) ≤
          ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R) := by
        have hsplit : ∑ R ∈ Finset.Icc 1 N, g (Int.fract ((R : ℝ) * Real.sqrt 8)) =
            ∑ R ∈ (Finset.Icc 1 N).filter (· < R₀), g (Int.fract ((R : ℝ) * Real.sqrt 8)) +
            ∑ R ∈ (Finset.Icc 1 N).filter (fun R => ¬ R < R₀),
              g (Int.fract ((R : ℝ) * Real.sqrt 8)) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        have hhead : ∑ R ∈ (Finset.Icc 1 N).filter (· < R₀),
            g (Int.fract ((R : ℝ) * Real.sqrt 8)) ≤ (R₀ : ℝ) * (16 / 1000 : ℝ) := by
          calc ∑ R ∈ (Finset.Icc 1 N).filter (· < R₀), g (Int.fract ((R : ℝ) * Real.sqrt 8))
              ≤ ∑ _R ∈ (Finset.Icc 1 N).filter (· < R₀), (16 / 1000 : ℝ) :=
                Finset.sum_le_sum fun R _ => hg_le_16 _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
            _ = (((Finset.Icc 1 N).filter (· < R₀)).card : ℝ) * (16 / 1000 : ℝ) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
            _ ≤ (R₀ : ℝ) * (16 / 1000 : ℝ) := by
                refine mul_le_mul_of_nonneg_right ?_ (by norm_num)
                have hsub : (Finset.Icc 1 N).filter (· < R₀) ⊆ Finset.range R₀ :=
                  fun x hx => Finset.mem_range.2 (Finset.mem_filter.1 hx).2
                exact_mod_cast le_trans (Finset.card_le_card hsub) (by simp)
        have htail : ∑ R ∈ (Finset.Icc 1 N).filter (fun R => ¬ R < R₀),
            g (Int.fract ((R : ℝ) * Real.sqrt 8)) ≤
            ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R) := by
          calc ∑ R ∈ (Finset.Icc 1 N).filter (fun R => ¬ R < R₀),
                g (Int.fract ((R : ℝ) * Real.sqrt 8))
              ≤ ∑ R ∈ (Finset.Icc 1 N).filter (fun R => ¬ R < R₀),
                  (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R) :=
                Finset.sum_le_sum fun R hR => hpt R (by have := (Finset.mem_filter.1 hR).2; omega)
            _ ≤ ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (maxSet R) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
                  mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
        linarith
      have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
      have heq : 1 / (N : ℝ) * (∑ R ∈ Finset.Icc 1 N, g (Int.fract ((R : ℝ) * Real.sqrt 8)) -
          (R₀ : ℝ) * (16 / 1000 : ℝ)) =
          1 / (N : ℝ) * ∑ R ∈ Finset.Icc 1 N, g (Int.fract ((R : ℝ) * Real.sqrt 8)) -
            (R₀ : ℝ) * (16 / 1000 : ℝ) / (N : ℝ) := by ring
      linarith
    have hw_tend : Tendsto w atTop (nhds (∫ t in (0 : ℝ)..1, g t)) := by
      have h1 := Weyl.weyl_tendsto_continuousOn_Icc Weyl.irrational_sqrt_eight hg_cont
      have h2 : Tendsto (fun N : ℕ => ((R₀ : ℝ) * (16 / 1000 : ℝ)) / (N : ℝ)) atTop (nhds 0) := by
        have ht := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          ((R₀ : ℝ) * (16 / 1000 : ℝ))
        simp only [mul_zero] at ht
        exact ht.congr fun N => by simp only [Function.comp_apply]; ring
      have hsub := h1.sub h2
      rw [sub_zero] at hsub
      exact hsub
    have hint_ge : (32 / 1000 : ℝ) / 3 * (1 - 2 * δ) ^ ((3 : ℝ) / 2) ≤ ∫ t in (0 : ℝ)..1, g t := by
      have hsplit : ∫ t in (0 : ℝ)..1, g t =
          (∫ t in (0 : ℝ)..(1 - 2 * δ), g t) + (∫ t in (1 - 2 * δ)..1, g t) :=
        (intervalIntegral.integral_add_adjacent_intervals
          (hg_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc le_rfl (by linarith))).intervalIntegrable
          (hg_cont.mono (by rw [Set.uIcc_of_le (by linarith)]; exact Set.Icc_subset_Icc (by linarith) le_rfl)).intervalIntegrable).symm
      have htail_nn : 0 ≤ ∫ t in (1 - 2 * δ)..1, g t :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => hg_nonneg t
      have hmain : ∫ t in (0 : ℝ)..(1 - 2 * δ), g t =
          (32 / 1000 : ℝ) / 3 * (1 - 2 * δ) ^ ((3 : ℝ) / 2) := by
        have hcongr : ∫ t in (0 : ℝ)..(1 - 2 * δ), g t =
            ∫ t in (0 : ℝ)..(1 - 2 * δ), (16 / 1000 : ℝ) * t ^ ((1 : ℝ) / 2) := by
          refine intervalIntegral.integral_congr fun t ht => ?_
          rw [Set.uIcc_of_le (by linarith)] at ht
          dsimp only [g]
          have h1 : 1 ≤ (1 - δ - t) / δ := (one_le_div hδ0).2 (by linarith [ht.2])
          rw [min_eq_left h1, max_eq_right (by norm_num), mul_one, Real.sqrt_eq_rpow]
        rw [hcongr, intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num))]
        have h0 : (0 : ℝ) ^ ((1 : ℝ) / 2 + 1) = 0 := Real.zero_rpow (by norm_num)
        rw [h0, sub_zero, show (1 : ℝ) / 2 + 1 = (3 : ℝ) / 2 by norm_num]
        ring
      linarith
    have hlim_le : Filter.liminf w atTop ≤ Filter.liminf u atTop :=
      Filter.liminf_le_liminf (by filter_upwards [eventually_ge_atTop 1] with N hN; exact hwu N hN)
        hw_tend.isBoundedUnder_ge hbd_hi.isCoboundedUnder_ge
    rw [hw_tend.liminf_eq] at hlim_le
    exact le_trans hint_ge hlim_le
  exact ⟨hlower, Filter.liminf_le_limsup hbd_hi hbd_lo, hupper⟩

end LatticeDisk.Maximisers
