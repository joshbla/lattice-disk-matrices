import LatticeDisk.Sawtooth.VanDerCorput
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Nat.Log

/-!
# Exponential sum bounds for the circular phase `√(ρ² - (x + α)²) - w`

We prove the dyadic-band van der Corput bound and sum over dyadic bands `H_k = ρ / 2^k`
to obtain the uniform bound
`‖∑ n ∈ Icc a b, e (q * (√(ρ² - (n + α)²) - w))‖ ≤ 176 * √q * √ρ + 66 * (1 / √q) * √ρ`
for every integer `q ≥ 1` and every interval `Icc a b` with `0 ≤ n + α ≤ ρ - 2`.
-/

namespace LatticeDisk.Sawtooth

open Real Complex

/-- Fourth root `x^(1/4)` defined via iterated `Real.sqrt`. -/
noncomputable def sqrt4 (x : ℝ) : ℝ := Real.sqrt (Real.sqrt x)

lemma sqrt4_nonneg (x : ℝ) : 0 ≤ sqrt4 x := Real.sqrt_nonneg _

lemma sqrt4_pos {x : ℝ} (hx : 0 < x) : 0 < sqrt4 x :=
  Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)

lemma sqrt4_sq (x : ℝ) : sqrt4 x ^ 2 = Real.sqrt x :=
  Real.sq_sqrt (Real.sqrt_nonneg x)

lemma sqrt4_mul {x y : ℝ} (hx : 0 ≤ x) :
    sqrt4 (x * y) = sqrt4 x * sqrt4 y := by
  unfold sqrt4
  rw [Real.sqrt_mul hx, Real.sqrt_mul (Real.sqrt_nonneg x)]

lemma sqrt4_le_of_pow_four {x c : ℝ} (hc : 0 ≤ c) (h : x ≤ c ^ 4) :
    sqrt4 x ≤ c := by
  have h1 : Real.sqrt x ≤ c ^ 2 := by
    rw [← Real.sqrt_sq (sq_nonneg c)]
    exact Real.sqrt_le_sqrt (by linarith)
  rw [← Real.sqrt_sq hc]
  exact Real.sqrt_le_sqrt h1

private lemma eq_of_sq_eq_sq {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x ^ 2 = y ^ 2) : x = y := by
  nlinarith

lemma hasDerivAt_circ {ρ y : ℝ} (hpos : 0 < ρ ^ 2 - y ^ 2) :
    HasDerivAt (fun t => Real.sqrt (ρ ^ 2 - t ^ 2))
      (-y / Real.sqrt (ρ ^ 2 - y ^ 2)) y := by
  have hpow : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y) y := by
    simpa using hasDerivAt_pow 2 y
  have hinner : HasDerivAt (fun t : ℝ => ρ ^ 2 - t ^ 2) (-(2 * y)) y :=
    hpow.const_sub (ρ ^ 2)
  have hcomp := (Real.hasDerivAt_sqrt hpos.ne').comp y hinner
  refine hcomp.congr_deriv ?_
  have hs : Real.sqrt (ρ ^ 2 - y ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hs]

lemma hasDerivAt_circ_deriv {ρ y : ℝ} (hpos : 0 < ρ ^ 2 - y ^ 2) :
    HasDerivAt (fun t => -t / Real.sqrt (ρ ^ 2 - t ^ 2))
      (-ρ ^ 2 / (Real.sqrt (ρ ^ 2 - y ^ 2)) ^ 3) y := by
  have hnum : HasDerivAt (fun t : ℝ => -t) (-1) y := (hasDerivAt_id y).neg
  have hden : HasDerivAt (fun t => Real.sqrt (ρ ^ 2 - t ^ 2))
      (-y / Real.sqrt (ρ ^ 2 - y ^ 2)) y := hasDerivAt_circ hpos
  have hs_pos : 0 < Real.sqrt (ρ ^ 2 - y ^ 2) := Real.sqrt_pos.mpr hpos
  have hdiv := hnum.div hden hs_pos.ne'
  refine hdiv.congr_deriv ?_
  have hsq : Real.sqrt (ρ ^ 2 - y ^ 2) ^ 2 = ρ ^ 2 - y ^ 2 := Real.sq_sqrt hpos.le
  field_simp [hs_pos.ne']
  nlinarith [hsq]

private lemma hasDerivAt_phase {ρ α w : ℝ} (q : ℕ) {x : ℝ}
    (hpos : 0 < ρ ^ 2 - (x + α) ^ 2) :
    HasDerivAt (fun t => (q : ℝ) * (Real.sqrt (ρ ^ 2 - (t + α) ^ 2) - w))
      (-(q : ℝ) * (x + α) / Real.sqrt (ρ ^ 2 - (x + α) ^ 2)) x := by
  have hshift : HasDerivAt (fun t : ℝ => t + α) 1 x := by
    simpa using (hasDerivAt_id x).add_const α
  have hc := (hasDerivAt_circ hpos).comp x hshift
  have hmul := (hc.sub_const w).const_mul (q : ℝ)
  simpa only [Function.comp_def] using hmul.congr_deriv (by ring)

private lemma hasDerivAt_phase_deriv {ρ α : ℝ} (q : ℕ) {x : ℝ}
    (hpos : 0 < ρ ^ 2 - (x + α) ^ 2) :
    HasDerivAt (fun t => -(q : ℝ) * (t + α) / Real.sqrt (ρ ^ 2 - (t + α) ^ 2))
      (-(q : ℝ) * ρ ^ 2 / (Real.sqrt (ρ ^ 2 - (x + α) ^ 2)) ^ 3) x := by
  have hshift : HasDerivAt (fun t : ℝ => t + α) 1 x := by
    simpa using (hasDerivAt_id x).add_const α
  have hc := (hasDerivAt_circ_deriv hpos).comp x hshift
  have hmul := hc.const_mul (q : ℝ)
  have hfun : (fun y : ℝ => (q : ℝ) * ((fun t => -t / Real.sqrt (ρ ^ 2 - t ^ 2)) ∘ fun t => t + α) y) =
      fun t => -(q : ℝ) * (t + α) / Real.sqrt (ρ ^ 2 - (t + α) ^ 2) := by
    ext t; simp only [Function.comp_def]; ring
  rw [hfun] at hmul
  exact hmul.congr_deriv (by ring)

private lemma phase_second_diff_ge {ρ H α w : ℝ} {q : ℕ} {a b : ℤ}
    (hρ0 : 0 < ρ) (hH0 : 0 < H)
    (hband : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      ρ * H / 2 < ρ ^ 2 - (x + α) ^ 2 ∧ ρ ^ 2 - (x + α) ^ 2 ≤ 2 * ρ * H)
    {n : ℤ} (hn : n ∈ Finset.Icc a (b - 2)) :
    let f : ℝ → ℝ := fun x => (q : ℝ) * (Real.sqrt (ρ ^ 2 - (x + α) ^ 2) - w)
    (q : ℝ) * ρ ^ 2 / (Real.sqrt (2 * ρ * H)) ^ 3 ≤
      (f ((n + 1 : ℤ) : ℝ) - f (n : ℝ)) - (f ((n + 2 : ℤ) : ℝ) - f ((n + 1 : ℤ) : ℝ)) := by
  intro f
  simp only [Finset.mem_Icc] at hn
  have hna : (a : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
  have hnb : (n : ℝ) + 2 ≤ (b : ℝ) := by exact_mod_cast (show n + 2 ≤ b by omega)
  set f' : ℝ → ℝ := fun x => -(q : ℝ) * (x + α) / Real.sqrt (ρ ^ 2 - (x + α) ^ 2)
  set f'' : ℝ → ℝ := fun x => -(q : ℝ) * ρ ^ 2 / (Real.sqrt (ρ ^ 2 - (x + α) ^ 2)) ^ 3
  have hd1 : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x := fun x hx =>
    hasDerivAt_phase q (by linarith [(hband x hx).1, mul_pos hρ0 hH0])
  have hd2 : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f' (f'' x) x := fun x hx =>
    hasDerivAt_phase_deriv q (by linarith [(hband x hx).1, mul_pos hρ0 hH0])
  set h : ℝ → ℝ := fun t => f t - f (t + 1)
  have hh_deriv : ∀ t ∈ Set.Icc (n : ℝ) ((n : ℝ) + 1), HasDerivAt h (f' t - f' (t + 1)) t := by
    intro t ht
    have ht1 : t ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : t + 1 ∈ Set.Icc (a : ℝ) (b : ℝ) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hshift : HasDerivAt (fun s : ℝ => s + 1) 1 t := by
      simpa using (hasDerivAt_id t).add_const (1 : ℝ)
    have hcomp := (hd1 (t + 1) ht2).comp t hshift
    rw [mul_one] at hcomp
    exact (hd1 t ht1).sub hcomp
  obtain ⟨ξ, hξ, hslope1⟩ := exists_hasDerivAt_eq_slope h (fun t => f' t - f' (t + 1))
    (by linarith : (n : ℝ) < (n : ℝ) + 1)
    (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
    (fun t ht => hh_deriv t ⟨ht.1.le, ht.2.le⟩)
  have hξ_sub : Set.Icc ξ (ξ + 1) ⊆ Set.Icc (a : ℝ) (b : ℝ) := fun t ht =>
    ⟨by linarith [hξ.1, ht.1], by linarith [hξ.2, ht.2]⟩
  obtain ⟨η, hη, hslope2⟩ := exists_hasDerivAt_eq_slope (fun s => -f' s) (fun t => -f'' t)
    (by linarith : ξ < ξ + 1)
    (fun t ht => (hd2 t (hξ_sub ht)).neg.continuousAt.continuousWithinAt)
    (fun t ht => (hd2 t (hξ_sub ⟨ht.1.le, ht.2.le⟩)).neg)
  have hη_mem : η ∈ Set.Icc (a : ℝ) (b : ℝ) := hξ_sub ⟨hη.1.le, hη.2.le⟩
  have heq : (f ((n + 1 : ℤ) : ℝ) - f (n : ℝ)) - (f ((n + 2 : ℤ) : ℝ) - f ((n + 1 : ℤ) : ℝ)) =
      -f'' η := by
    have hc1 : ((n + 1 : ℤ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
    have hc2 : ((n + 2 : ℤ) : ℝ) = (n : ℝ) + 1 + 1 := by push_cast; ring
    rw [hc1, hc2]
    have h1 : h ((n : ℝ) + 1) - h (n : ℝ) = f' ξ - f' (ξ + 1) := by
      have : (n : ℝ) + 1 - (n : ℝ) = 1 := by ring
      rw [this, div_one] at hslope1
      exact hslope1.symm
    have h2 : (-f' (ξ + 1)) - (-f' ξ) = -f'' η := by
      have : ξ + 1 - ξ = 1 := by ring
      rw [this, div_one] at hslope2
      exact hslope2.symm
    dsimp only [h] at h1
    linarith
  rw [heq]
  dsimp only [f'']
  have hrad := hband η hη_mem
  have hpos_η : 0 < ρ ^ 2 - (η + α) ^ 2 := by linarith [hrad.1, mul_pos hρ0 hH0]
  have hpow_le : (Real.sqrt (ρ ^ 2 - (η + α) ^ 2)) ^ 3 ≤ (Real.sqrt (2 * ρ * H)) ^ 3 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hrad.2) 3
  have hneg : -(-(q : ℝ) * ρ ^ 2 / Real.sqrt (ρ ^ 2 - (η + α) ^ 2) ^ 3) =
      (q : ℝ) * ρ ^ 2 / Real.sqrt (ρ ^ 2 - (η + α) ^ 2) ^ 3 := by ring
  rw [hneg]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_le

private lemma phase_first_diff_span_le {ρ H α w : ℝ} {q : ℕ} {a b : ℤ}
    (hρ0 : 0 < ρ) (hH0 : 0 < H) (hab : a + 1 ≤ b)
    (hreal : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), 0 ≤ x + α ∧ x + α ≤ ρ)
    (hband : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), ρ * H / 2 < ρ ^ 2 - (x + α) ^ 2) :
    let f : ℝ → ℝ := fun x => (q : ℝ) * (Real.sqrt (ρ ^ 2 - (x + α) ^ 2) - w)
    (f ((a + 1 : ℤ) : ℝ) - f (a : ℝ)) - (f (b : ℝ) - f ((b - 1 : ℤ) : ℝ)) ≤
      (q : ℝ) * Real.sqrt (2 * ρ / H) := by
  intro f
  set f' : ℝ → ℝ := fun x => -(q : ℝ) * (x + α) / Real.sqrt (ρ ^ 2 - (x + α) ^ 2)
  have hd1 : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ), HasDerivAt f (f' x) x := fun x hx =>
    hasDerivAt_phase q (by linarith [hband x hx, mul_pos hρ0 hH0])
  have hab_r : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
  have ha_sub : Set.Icc (a : ℝ) ((a : ℝ) + 1) ⊆ Set.Icc (a : ℝ) (b : ℝ) := fun t ht =>
    ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨ξ₁, hξ₁, hslope_a⟩ := exists_hasDerivAt_eq_slope f f'
    (by linarith : (a : ℝ) < (a : ℝ) + 1)
    (fun t ht => (hd1 t (ha_sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd1 t (ha_sub ⟨ht.1.le, ht.2.le⟩))
  have hfa_le : f ((a + 1 : ℤ) : ℝ) - f (a : ℝ) ≤ 0 := by
    have hc : ((a + 1 : ℤ) : ℝ) = (a : ℝ) + 1 := by push_cast; ring
    rw [hc]
    have : (a : ℝ) + 1 - (a : ℝ) = 1 := by ring
    rw [this, div_one] at hslope_a
    rw [← hslope_a]
    dsimp only [f']
    have h0 := (hreal ξ₁ (ha_sub ⟨hξ₁.1.le, hξ₁.2.le⟩)).1
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [Nat.cast_nonneg (α := ℝ) q])
      (Real.sqrt_nonneg _)
  have hb_sub : Set.Icc ((b : ℝ) - 1) (b : ℝ) ⊆ Set.Icc (a : ℝ) (b : ℝ) := fun t ht =>
    ⟨by linarith [ht.1], ht.2⟩
  obtain ⟨ξ₂, hξ₂, hslope_b⟩ := exists_hasDerivAt_eq_slope f f'
    (by linarith : (b : ℝ) - 1 < (b : ℝ))
    (fun t ht => (hd1 t (hb_sub ht)).continuousAt.continuousWithinAt)
    (fun t ht => hd1 t (hb_sub ⟨ht.1.le, ht.2.le⟩))
  have hfb_ge : -((q : ℝ) * Real.sqrt (2 * ρ / H)) ≤ f (b : ℝ) - f ((b - 1 : ℤ) : ℝ) := by
    have hc : ((b - 1 : ℤ) : ℝ) = (b : ℝ) - 1 := by push_cast; ring
    rw [hc]
    have : (b : ℝ) - ((b : ℝ) - 1) = 1 := by ring
    rw [this, div_one] at hslope_b
    rw [← hslope_b]
    dsimp only [f']
    have hξ₂_mem : ξ₂ ∈ Set.Icc (a : ℝ) (b : ℝ) := hb_sub ⟨hξ₂.1.le, hξ₂.2.le⟩
    have hsq_ge : Real.sqrt (ρ * H / 2) ≤ Real.sqrt (ρ ^ 2 - (ξ₂ + α) ^ 2) :=
      Real.sqrt_le_sqrt (hband ξ₂ hξ₂_mem).le
    have hsq_pos : 0 < Real.sqrt (ρ * H / 2) := Real.sqrt_pos.mpr (by positivity)
    have hfrac : (ξ₂ + α) / Real.sqrt (ρ ^ 2 - (ξ₂ + α) ^ 2) ≤ Real.sqrt (2 * ρ / H) := by
      calc (ξ₂ + α) / Real.sqrt (ρ ^ 2 - (ξ₂ + α) ^ 2)
          ≤ ρ / Real.sqrt (ρ ^ 2 - (ξ₂ + α) ^ 2) :=
            div_le_div_of_nonneg_right (hreal ξ₂ hξ₂_mem).2 (Real.sqrt_nonneg _)
        _ ≤ ρ / Real.sqrt (ρ * H / 2) :=
            div_le_div_of_nonneg_left hρ0.le hsq_pos hsq_ge
        _ = Real.sqrt (2 * ρ / H) := by
            have h1 : 0 ≤ ρ / Real.sqrt (ρ * H / 2) := by positivity
            have h2 : 0 ≤ Real.sqrt (2 * ρ / H) := Real.sqrt_nonneg _
            have hsq : (ρ / Real.sqrt (ρ * H / 2)) ^ 2 = (Real.sqrt (2 * ρ / H)) ^ 2 := by
              rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
              field_simp [hρ0.ne', hH0.ne']
            nlinarith
    have heq : -(q : ℝ) * (ξ₂ + α) / Real.sqrt (ρ ^ 2 - (ξ₂ + α) ^ 2) =
        -((q : ℝ) * ((ξ₂ + α) / Real.sqrt (ρ ^ 2 - (ξ₂ + α) ^ 2))) := by ring
    rw [heq]
    nlinarith [Nat.cast_nonneg (α := ℝ) q]
  linarith

/-- Exponential sum bound on a single dyadic band `H / 2 < ρ - (n + α) ≤ H` with `H ≥ 2`. -/
theorem circle_exp_sum_band {ρ H α w : ℝ} {q : ℕ} {a b : ℤ}
    (hρ : 2 ≤ ρ) (hH2 : 2 ≤ H) (_hHρ : H ≤ ρ) (hq : 1 ≤ q)
    (hband : ∀ n ∈ Finset.Icc a b,
      0 ≤ (n : ℝ) + α ∧ H / 2 < ρ - ((n : ℝ) + α) ∧ ρ - ((n : ℝ) + α) ≤ H) :
    ‖∑ n ∈ Finset.Icc a b, e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ ≤
      22 * (Real.sqrt q * sqrt4 ρ * sqrt4 H +
        (1 / Real.sqrt q) * (1 / sqrt4 ρ) * (Real.sqrt H * sqrt4 H)) := by
  have hρ0 : 0 < ρ := by linarith
  have hH0 : 0 < H := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hsq_q : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq4_ρ : 0 < sqrt4 ρ := sqrt4_pos hρ0
  have hsq4_H : 0 < sqrt4 H := sqrt4_pos hH0
  have hsq_H : 0 < Real.sqrt H := Real.sqrt_pos.mpr hH0
  set A : ℝ := Real.sqrt q * sqrt4 ρ * sqrt4 H
  set B : ℝ := (1 / Real.sqrt q) * (1 / sqrt4 ρ) * (Real.sqrt H * sqrt4 H)
  have hA0 : 0 < A := by positivity
  have hB0 : 0 < B := by positivity
  have hAB : A * B = H := by
    dsimp only [A, B]
    have hsq : sqrt4 H * sqrt4 H = Real.sqrt H := by rw [← sq, sqrt4_sq H]
    have hsq2 : Real.sqrt H * Real.sqrt H = H := Real.mul_self_sqrt hH0.le
    calc Real.sqrt q * sqrt4 ρ * sqrt4 H *
          (1 / Real.sqrt q * (1 / sqrt4 ρ) * (Real.sqrt H * sqrt4 H))
        = (Real.sqrt q / Real.sqrt q) * (sqrt4 ρ / sqrt4 ρ) *
            (Real.sqrt H * (sqrt4 H * sqrt4 H)) := by ring
      _ = H := by rw [div_self hsq_q.ne', div_self hsq4_ρ.ne', one_mul, one_mul, hsq, hsq2]
  set lam : ℝ := (q : ℝ) * ρ ^ 2 / (Real.sqrt (2 * ρ * H)) ^ 3
  have hlam0 : 0 < lam := by positivity
  have hsqrt_lam_inv : 1 / Real.sqrt lam = sqrt4 8 * B := by
    have hlhs0 : 0 ≤ 1 / Real.sqrt lam := by positivity
    have hrhs0 : 0 ≤ sqrt4 8 * B := mul_nonneg (sqrt4_nonneg 8) hB0.le
    have hsq : (1 / Real.sqrt lam) ^ 2 = (sqrt4 8 * B) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hlam0.le, mul_pow, sqrt4_sq 8]
      dsimp only [lam, B]
      rw [one_div_div, mul_pow, mul_pow, mul_pow, div_pow, div_pow, one_pow,
        Real.sq_sqrt hq0.le, sqrt4_sq ρ, Real.sq_sqrt hH0.le, sqrt4_sq H]
      have h8 : Real.sqrt (2 * ρ * H) ^ 3 = Real.sqrt 8 * (ρ * Real.sqrt ρ) * (H * Real.sqrt H) := by
        have h2ρH : Real.sqrt (2 * ρ * H) = Real.sqrt 2 * Real.sqrt ρ * Real.sqrt H := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        have h8eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
          rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by positivity),
            Real.sqrt_sq (by norm_num)]
        rw [h2ρH, h8eq]
        calc (Real.sqrt 2 * Real.sqrt ρ * Real.sqrt H) ^ 3
            = (Real.sqrt 2 ^ 2 * Real.sqrt 2) * (Real.sqrt ρ ^ 2 * Real.sqrt ρ) *
                (Real.sqrt H ^ 2 * Real.sqrt H) := by ring
          _ = (2 * Real.sqrt 2) * (ρ * Real.sqrt ρ) * (H * Real.sqrt H) := by
              rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt hρ0.le, Real.sq_sqrt hH0.le]
      rw [h8]
      field_simp [hq0.ne', hρ0.ne', (Real.sqrt_pos.mpr hρ0).ne']
      exact Real.sq_sqrt hρ0.le
    exact eq_of_sq_eq_sq hlhs0 hrhs0 hsq
  have hH_sqrt_lam : H * Real.sqrt lam = (1 / sqrt4 8) * A := by
    have hne8 : sqrt4 8 ≠ 0 := (sqrt4_pos (by norm_num)).ne'
    have hinv : Real.sqrt lam = 1 / (sqrt4 8 * B) := by
      rw [← hsqrt_lam_inv, one_div_one_div]
    rw [hinv, ← hAB]
    field_simp [hne8, hB0.ne']
  have hsqrt4_2_le : sqrt4 2 ≤ 2 := sqrt4_le_of_pow_four (by norm_num) (by norm_num)
  have hsqrt4_8_le : sqrt4 8 ≤ 2 := sqrt4_le_of_pow_four (by norm_num) (by norm_num)
  have hsqrt4_8_ge : 1 ≤ sqrt4 8 := by
    have h1 : (1 : ℝ) ≤ Real.sqrt 8 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt h1
  -- Case 0: empty interval
  by_cases hab_le : b < a
  · rw [Finset.Icc_eq_empty (not_le.mpr hab_le), Finset.sum_empty, norm_zero]
    positivity
  push Not at hab_le
  -- Case 1: at most 2 points (b ≤ a + 1)
  by_cases hshort : b ≤ a + 1
  · have hcard : ((Finset.Icc a b).card : ℝ) ≤ 2 := by
      have hicc : ((Finset.Icc a b).card : ℤ) = b - a + 1 := by rw [Int.card_Icc]; omega
      have : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by exact_mod_cast hicc
      have hba : (b : ℝ) ≤ (a : ℝ) + 1 := by exact_mod_cast hshort
      linarith
    have hnorm_le : ‖∑ n ∈ Finset.Icc a b,
        e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ ≤ 2 := by
      calc ‖∑ n ∈ Finset.Icc a b, e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖
          ≤ ∑ n ∈ Finset.Icc a b, ‖e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ :=
            norm_sum_le _ _
        _ = ((Finset.Icc a b).card : ℝ) := by simp [norm_e]
        _ ≤ 2 := hcard
    have hamgm : 2 ≤ A + B := by
      have h1 : 2 * Real.sqrt H ≤ A + B := by
        have hsq : (Real.sqrt A - Real.sqrt B) ^ 2 ≥ 0 := sq_nonneg _
        have hmul : Real.sqrt A * Real.sqrt B = Real.sqrt H := by
          rw [← Real.sqrt_mul hA0.le, hAB]
        nlinarith [Real.sq_sqrt hA0.le, Real.sq_sqrt hB0.le, hsq, hmul]
      have h2 : (1 : ℝ) ≤ Real.sqrt H := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
      linarith
    linarith
  push Not at hshort
  -- Case 2: λ ≥ 1/4
  by_cases hlam_ge : 1 / 4 ≤ lam
  · have ha_mem := hband a (Finset.left_mem_Icc.mpr hab_le)
    have hb_mem := hband b (Finset.right_mem_Icc.mpr hab_le)
    have hcard : ((Finset.Icc a b).card : ℝ) ≤ H := by
      have hicc : ((Finset.Icc a b).card : ℤ) = b - a + 1 := by rw [Int.card_Icc]; omega
      have hcast : ((Finset.Icc a b).card : ℝ) = (b : ℝ) - (a : ℝ) + 1 := by exact_mod_cast hicc
      linarith [ha_mem.2.2, hb_mem.2.1]
    have hsqrt_ge : 1 / 2 ≤ Real.sqrt lam := by
      have h1 : Real.sqrt (1 / 4) ≤ Real.sqrt lam := Real.sqrt_le_sqrt hlam_ge
      have h2 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      linarith
    have hH_le_A : H ≤ 2 * A := by
      have h1 : H ≤ 2 * (H * Real.sqrt lam) := by nlinarith
      rw [hH_sqrt_lam] at h1
      have h2 : (1 / sqrt4 8) * A ≤ A := by
        have : 1 / sqrt4 8 ≤ 1 := (div_le_one (sqrt4_pos (by norm_num))).mpr hsqrt4_8_ge
        nlinarith
      linarith
    calc ‖∑ n ∈ Finset.Icc a b, e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖
        ≤ ∑ n ∈ Finset.Icc a b, ‖e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ :=
          norm_sum_le _ _
      _ = ((Finset.Icc a b).card : ℝ) := by simp [norm_e]
      _ ≤ H := hcard
      _ ≤ 2 * A := hH_le_A
      _ ≤ 22 * (A + B) := by linarith
  -- Case 3: a + 2 ≤ b and λ < 1/4
  push Not at hlam_ge
  have ha_mem := hband a (Finset.left_mem_Icc.mpr hab_le)
  have hb_mem := hband b (Finset.right_mem_Icc.mpr hab_le)
  have hreal_band : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      0 ≤ x + α ∧ H / 2 < ρ - (x + α) ∧ ρ - (x + α) ≤ H := fun x hx =>
    ⟨by linarith [hx.1, ha_mem.1], by linarith [hx.2, hb_mem.2.1], by linarith [hx.1, ha_mem.2.2]⟩
  have hrad_bounds : ∀ x ∈ Set.Icc (a : ℝ) (b : ℝ),
      ρ * H / 2 < ρ ^ 2 - (x + α) ^ 2 ∧ ρ ^ 2 - (x + α) ^ 2 ≤ 2 * ρ * H := by
    intro x hx
    obtain ⟨h0, hlo, hhi⟩ := hreal_band x hx
    have hfac : ρ ^ 2 - (x + α) ^ 2 = (ρ - (x + α)) * (ρ + (x + α)) := by ring
    rw [hfac]
    exact ⟨by nlinarith, by nlinarith⟩
  set L : ℝ := (q : ℝ) * Real.sqrt (2 * ρ / H)
  have hL0 : 0 ≤ L := by positivity
  have hstep : ∀ n ∈ Finset.Icc a (b - 2),
      lam ≤ ((q : ℝ) * (Real.sqrt (ρ ^ 2 - (((n + 1 : ℤ) : ℝ) + α) ^ 2) - w) -
          (q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w)) -
        ((q : ℝ) * (Real.sqrt (ρ ^ 2 - (((n + 2 : ℤ) : ℝ) + α) ^ 2) - w) -
          (q : ℝ) * (Real.sqrt (ρ ^ 2 - (((n + 1 : ℤ) : ℝ) + α) ^ 2) - w)) :=
    fun n hn => phase_second_diff_ge hρ0 hH0 hrad_bounds hn
  have hspan : ((q : ℝ) * (Real.sqrt (ρ ^ 2 - (((a + 1 : ℤ) : ℝ) + α) ^ 2) - w) -
        (q : ℝ) * (Real.sqrt (ρ ^ 2 - ((a : ℝ) + α) ^ 2) - w)) -
      ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((b : ℝ) + α) ^ 2) - w) -
        (q : ℝ) * (Real.sqrt (ρ ^ 2 - (((b - 1 : ℤ) : ℝ) + α) ^ 2) - w)) ≤ L :=
    phase_first_diff_span_le hρ0 hH0 (by omega)
      (fun x hx => ⟨(hreal_band x hx).1, by linarith [(hreal_band x hx).2.1]⟩)
      (fun x hx => (hrad_bounds x hx).1)
  have hvdc := van_der_corput_discrete
    (fun n : ℤ => (q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))
    (by omega) hlam0 hlam_ge hL0 hstep hspan
  have hL_div : L / Real.sqrt lam = 2 * sqrt4 2 * A := by
    have h1 : 0 ≤ L / Real.sqrt lam := by positivity
    have h2 : 0 ≤ 2 * sqrt4 2 * A := mul_nonneg (mul_nonneg (by norm_num) (sqrt4_nonneg 2)) hA0.le
    have hsq : (L / Real.sqrt lam) ^ 2 = (2 * sqrt4 2 * A) ^ 2 := by
      rw [div_pow, Real.sq_sqrt hlam0.le]
      dsimp only [L, lam, A]
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow, mul_pow, mul_pow, mul_pow,
        sqrt4_sq 2, Real.sq_sqrt hq0.le, sqrt4_sq ρ, sqrt4_sq H]
      have h2ρH : Real.sqrt (2 * ρ * H) ^ 3 = 2 * ρ * H * (Real.sqrt 2 * Real.sqrt ρ * Real.sqrt H) := by
        have hmul : Real.sqrt (2 * ρ * H) = Real.sqrt 2 * Real.sqrt ρ * Real.sqrt H := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
        calc Real.sqrt (2 * ρ * H) ^ 3
            = Real.sqrt (2 * ρ * H) ^ 2 * Real.sqrt (2 * ρ * H) := by ring
          _ = (2 * ρ * H) * (Real.sqrt 2 * Real.sqrt ρ * Real.sqrt H) := by
              rw [Real.sq_sqrt (by positivity), hmul]
      rw [div_div_eq_mul_div, h2ρH]
      field_simp [hq0.ne', hρ0.ne', hH0.ne']
    exact eq_of_sq_eq_sq h1 h2 hsq
  have hbound_final : (5 * L + 11) / Real.sqrt lam ≤ 22 * (A + B) := by
    have hsplit : (5 * L + 11) / Real.sqrt lam = 5 * (L / Real.sqrt lam) + 11 * (1 / Real.sqrt lam) := by
      ring
    rw [hsplit, hL_div, hsqrt_lam_inv]
    have h1 : 5 * (2 * sqrt4 2 * A) ≤ 20 * A := by
      have : sqrt4 2 * A ≤ 2 * A := mul_le_mul_of_nonneg_right hsqrt4_2_le hA0.le
      linarith
    have h2 : 11 * (sqrt4 8 * B) ≤ 22 * B := by
      have : sqrt4 8 * B ≤ 2 * B := mul_le_mul_of_nonneg_right hsqrt4_8_le hB0.le
      linarith
    linarith
  exact le_trans hvdc hbound_final

/-- Exponential sum bound on any interval `Icc a b` with `0 ≤ n + α` and `2 ≤ ρ - (n + α)`. -/
theorem circle_exp_sum_full {ρ α w : ℝ} {q : ℕ} {a b : ℤ}
    (hρ : 2 ≤ ρ) (hq : 1 ≤ q)
    (hdom : ∀ n ∈ Finset.Icc a b, 0 ≤ (n : ℝ) + α ∧ 2 ≤ ρ - ((n : ℝ) + α)) :
    ‖∑ n ∈ Finset.Icc a b, e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ ≤
      176 * Real.sqrt q * Real.sqrt ρ + 66 * (1 / Real.sqrt q) * Real.sqrt ρ := by
  have hρ0 : 0 < ρ := by linarith
  have hq0 : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  set m : ℕ := ⌊ρ / 2⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by norm_num; linarith)
  set K : ℕ := Nat.log 2 m
  have hpow_le : (2 : ℝ) ^ K ≤ ρ / 2 := by
    have h1 : 2 ^ K ≤ m := Nat.pow_log_le_self 2 (by omega)
    have h2 : (m : ℝ) ≤ ρ / 2 := Nat.floor_le (by linarith)
    exact le_trans (by exact_mod_cast h1) h2
  have hlt_pow : ρ / 2 < (2 : ℝ) ^ (K + 1) := by
    have h1 : m + 1 ≤ 2 ^ (K + 1) :=
      Nat.succ_le_of_lt (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) m)
    have h2 : (m : ℝ) + 1 ≤ (2 : ℝ) ^ (K + 1) := by exact_mod_cast h1
    have h3 : ρ / 2 < (m : ℝ) + 1 := Nat.lt_floor_add_one (ρ / 2)
    linarith
  set H : ℕ → ℝ := fun k => ρ / (2 : ℝ) ^ k
  set band : ℕ → Finset ℤ := fun k =>
    (Finset.Icc a b).filter (fun n => H k / 2 < ρ - ((n : ℝ) + α) ∧ ρ - ((n : ℝ) + α) ≤ H k)
  -- Dyadic bands are pairwise disjoint
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (K + 1)) : Set ℕ) band := by
    intro k₁ _ k₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro n hn₁ hn₂
    simp only [band, Finset.mem_filter] at hn₁ hn₂
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : (2 : ℝ) ^ (k₁ + 1) ≤ (2 : ℝ) ^ k₂ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hlt)
      have hHle : H k₂ ≤ H k₁ / 2 := by
        dsimp only [H]
        rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_left hρ0.le (by positivity) hpow
      linarith [hn₁.2.1, hn₂.2.2]
    · have hpow : (2 : ℝ) ^ (k₂ + 1) ≤ (2 : ℝ) ^ k₁ := by
        exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (Nat.succ_le_of_lt hgt)
      have hHle : H k₁ ≤ H k₂ / 2 := by
        dsimp only [H]
        rw [div_div, ← pow_succ]
        exact div_le_div_of_nonneg_left hρ0.le (by positivity) hpow
      linarith [hn₂.2.1, hn₁.2.2]
  -- Dyadic bands cover Finset.Icc a b
  have hcover : Finset.Icc a b = (Finset.range (K + 1)).biUnion band := by
    ext n
    simp only [Finset.mem_biUnion, Finset.mem_range, band, Finset.mem_filter]
    constructor
    · intro hn
      obtain ⟨h0, h2⟩ := hdom n hn
      set t := ρ - ((n : ℝ) + α)
      have ht_le : t ≤ ρ := by linarith
      have ht_gt : H K / 2 < t := by
        dsimp only [H]
        rw [div_div, ← pow_succ]
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (K + 1) := by positivity
        have hlt2 : ρ / (2 : ℝ) ^ (K + 1) < 2 := by
          rw [div_lt_iff₀ hpos]; linarith
        linarith
      have hex : ∃ k ≤ K, H k / 2 < t ∧ t ≤ H k := by
        classical
        have hP : ∃ k, H k / 2 < t := ⟨K, ht_gt⟩
        set k := Nat.find hP
        have hk_spec : H k / 2 < t := Nat.find_spec hP
        have hk_le : k ≤ K := Nat.find_min' hP ht_gt
        refine ⟨k, hk_le, hk_spec, ?_⟩
        by_cases hk0 : k = 0
        · rw [hk0]; dsimp only [H]; simp [ht_le]
        · have hj_lt : k - 1 < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos
          have hj_not := Nat.find_min hP hj_lt
          push Not at hj_not
          have heq : H (k - 1) / 2 = H k := by
            dsimp only [H]
            rw [div_div, ← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)]
          linarith
      obtain ⟨k, hk_le, hlo, hhi⟩ := hex
      exact ⟨k, Nat.lt_succ_of_le hk_le, hn, hlo, hhi⟩
    · rintro ⟨_, _, hn, _, _⟩
      exact hn
  -- Bound each band
  have hband_bound : ∀ k ∈ Finset.range (K + 1),
      ‖∑ n ∈ band k, e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ ≤
        22 * (Real.sqrt q * sqrt4 ρ * sqrt4 (H k) +
          (1 / Real.sqrt q) * (1 / sqrt4 ρ) * (Real.sqrt (H k) * sqrt4 (H k))) := by
    intro k hk
    have hk_le : k ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hne : (band k).Nonempty
    · have hconv : ∀ x ∈ band k, ∀ y ∈ band k, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ band k := by
        intro x hx y hy z hxz hzy
        simp only [band, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
        have hxz' : (x : ℝ) ≤ (z : ℝ) := by exact_mod_cast hxz
        have hzy' : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hzy
        exact ⟨⟨by omega, by omega⟩, by linarith [hy.2.1], by linarith [hx.2.2]⟩
      rw [finset_eq_Icc_of_convex hne hconv]
      have hHk2 : 2 ≤ H k := by
        dsimp only [H]
        have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ K := by
          exact_mod_cast Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) hk_le
        rw [le_div_iff₀ (by positivity)]
        linarith
      have hHkρ : H k ≤ ρ := by
        dsimp only [H]
        have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
        exact div_le_self hρ0.le hpow
      refine circle_exp_sum_band hρ hHk2 hHkρ hq ?_
      intro n hn
      rw [← finset_eq_Icc_of_convex hne hconv] at hn
      simp only [band, Finset.mem_filter] at hn
      exact ⟨(hdom n hn.1).1, hn.2.1, hn.2.2⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
      have h1 : 0 ≤ Real.sqrt q * sqrt4 ρ * sqrt4 (H k) :=
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sqrt4_nonneg _)) (sqrt4_nonneg _)
      have h2 : 0 ≤ (1 / Real.sqrt q) * (1 / sqrt4 ρ) * (Real.sqrt (H k) * sqrt4 (H k)) :=
        mul_nonneg (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
          (div_nonneg zero_le_one (sqrt4_nonneg _)))
          (mul_nonneg (Real.sqrt_nonneg _) (sqrt4_nonneg _))
      linarith
  -- Geometric series bounds
  set r1 : ℝ := sqrt4 (1 / 2)
  set r3 : ℝ := Real.sqrt (1 / 2) * sqrt4 (1 / 2)
  have hr1_nonneg : 0 ≤ r1 := sqrt4_nonneg _
  have hr1_le : r1 ≤ 7 / 8 := sqrt4_le_of_pow_four (by norm_num) (by norm_num)
  have hr3_nonneg : 0 ≤ r3 := mul_nonneg (Real.sqrt_nonneg _) (sqrt4_nonneg _)
  have hr3_le : r3 ≤ 2 / 3 := by
    have h1 : r3 = sqrt4 (1 / 8) := by
      dsimp only [r3]
      have hsq : Real.sqrt (1 / 2) = sqrt4 (1 / 4) := by
        unfold sqrt4
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hsq, ← sqrt4_mul (by norm_num)]
      norm_num
    rw [h1]
    exact sqrt4_le_of_pow_four (by norm_num) (by norm_num)
  have hgeom1 : ∑ k ∈ Finset.range (K + 1), r1 ^ k ≤ 8 := by
    rw [geom_sum_eq (by linarith : r1 ≠ 1)]
    have heq : (r1 ^ (K + 1) - 1) / (r1 - 1) = (1 - r1 ^ (K + 1)) / (1 - r1) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [heq]
    calc (1 - r1 ^ (K + 1)) / (1 - r1)
        ≤ 1 / (1 - r1) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr1_nonneg (K + 1)]) (by linarith)
      _ ≤ 1 / (1 - 7 / 8) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 8 := by norm_num
  have hgeom3 : ∑ k ∈ Finset.range (K + 1), r3 ^ k ≤ 3 := by
    rw [geom_sum_eq (by linarith : r3 ≠ 1)]
    have heq : (r3 ^ (K + 1) - 1) / (r3 - 1) = (1 - r3 ^ (K + 1)) / (1 - r3) := by
      rw [← neg_div_neg_eq]; congr 1 <;> ring
    rw [heq]
    calc (1 - r3 ^ (K + 1)) / (1 - r3)
        ≤ 1 / (1 - r3) := div_le_div_of_nonneg_right (by linarith [pow_nonneg hr3_nonneg (K + 1)]) (by linarith)
      _ ≤ 1 / (1 - 2 / 3) := one_div_le_one_div_of_le (by norm_num) (by linarith)
      _ = 3 := by norm_num
  -- Rewrite H_k powers as ρ powers times r1^k, r3^k
  have hHk_1 : ∀ k : ℕ, sqrt4 (H k) = sqrt4 ρ * r1 ^ k := by
    intro k
    dsimp only [H, r1]
    rw [div_eq_mul_inv, ← inv_pow, sqrt4_mul hρ0.le]
    congr 1
    induction k with
    | zero => simp [sqrt4]
    | succ j ih =>
      rw [pow_succ, pow_succ, sqrt4_mul (by positivity), ih]
      simp [one_div]
  have hHk_3 : ∀ k : ℕ, Real.sqrt (H k) * sqrt4 (H k) = Real.sqrt ρ * sqrt4 ρ * r3 ^ k := by
    intro k
    have hsq : Real.sqrt (H k) = Real.sqrt ρ * (Real.sqrt (1 / 2)) ^ k := by
      dsimp only [H]
      rw [div_eq_mul_inv, ← inv_pow, Real.sqrt_mul hρ0.le]
      congr 1
      induction k with
      | zero => simp
      | succ j ih =>
        rw [pow_succ, pow_succ, Real.sqrt_mul (by positivity), ih]
        simp [one_div]
    rw [hsq, hHk_1 k]
    dsimp only [r3]
    rw [mul_pow]
    ring
  have hsq4_sq_ρ : sqrt4 ρ * sqrt4 ρ = Real.sqrt ρ := by
    rw [← sq, sqrt4_sq ρ]
  calc ‖∑ n ∈ Finset.Icc a b, e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖
      = ‖∑ k ∈ Finset.range (K + 1), ∑ n ∈ band k,
          e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ := by
        rw [hcover, Finset.sum_biUnion hdisj]
    _ ≤ ∑ k ∈ Finset.range (K + 1),
          ‖∑ n ∈ band k, e ((q : ℝ) * (Real.sqrt (ρ ^ 2 - ((n : ℝ) + α) ^ 2) - w))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k ∈ Finset.range (K + 1),
          22 * (Real.sqrt q * sqrt4 ρ * sqrt4 (H k) +
            (1 / Real.sqrt q) * (1 / sqrt4 ρ) * (Real.sqrt (H k) * sqrt4 (H k))) :=
        Finset.sum_le_sum hband_bound
    _ = 22 * (Real.sqrt q * Real.sqrt ρ * ∑ k ∈ Finset.range (K + 1), r1 ^ k +
          (1 / Real.sqrt q) * Real.sqrt ρ * ∑ k ∈ Finset.range (K + 1), r3 ^ k) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hHk_1 k]
          calc Real.sqrt q * sqrt4 ρ * (sqrt4 ρ * r1 ^ k)
              = Real.sqrt q * (sqrt4 ρ * sqrt4 ρ) * r1 ^ k := by ring
            _ = Real.sqrt q * Real.sqrt ρ * r1 ^ k := by rw [hsq4_sq_ρ]
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hHk_3 k]
          have hne : sqrt4 ρ ≠ 0 := (sqrt4_pos hρ0).ne'
          field_simp [hne]
    _ ≤ 22 * (Real.sqrt q * Real.sqrt ρ * 8 + (1 / Real.sqrt q) * Real.sqrt ρ * 3) := by
        gcongr
    _ = 176 * Real.sqrt q * Real.sqrt ρ + 66 * (1 / Real.sqrt q) * Real.sqrt ρ := by ring

end LatticeDisk.Sawtooth
