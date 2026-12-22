import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Sawtooth smoothing and Fourier expansion

We bound the sawtooth function `ψ(z) = fract(z) - 1/2` from below and above by short-interval
averages expressed as finite differences of the periodized second Bernoulli polynomial `P₂(x)`.
Using Mathlib's Fourier cosine series for `B₂`, we obtain an absolutely convergent Fourier
expansion for the smoothed sawtooth and reduce finite sawtooth sums to exponential sums
without requiring Erdős–Turán or Koksma.
-/

namespace LatticeDisk.Sawtooth

open Real Complex

/-- The sawtooth function `ψ(z) = {z} - 1/2`. -/
noncomputable def psi (z : ℝ) : ℝ := Int.fract z - 1 / 2

lemma abs_psi_le (z : ℝ) : |psi z| ≤ 1 / 2 := by
  rw [psi, abs_le]
  have h0 := Int.fract_nonneg z
  have h1 := Int.fract_lt_one z
  constructor <;> linarith

/-- The additive character `e(x) = exp(2πix)`. -/
noncomputable def e (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * x)

lemma e_eq_exp_I_mul (x : ℝ) : e x = Complex.exp (Complex.I * (2 * Real.pi * x : ℝ)) := by
  unfold e
  congr 1
  push_cast
  ring

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_sub (x y : ℝ) : e (x - y) = e x * e (-y) := by
  rw [sub_eq_add_neg, e_add]

lemma norm_e (x : ℝ) : ‖e x‖ = 1 := by
  rw [e_eq_exp_I_mul]
  exact Complex.norm_exp_I_mul_ofReal _

lemma e_re (x : ℝ) : (e x).re = Real.cos (2 * Real.pi * x) := by
  rw [e_eq_exp_I_mul, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma e_im (x : ℝ) : (e x).im = Real.sin (2 * Real.pi * x) := by
  rw [e_eq_exp_I_mul, mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]
  ring

lemma e_add_int (x : ℝ) (k : ℤ) : e (x + k) = e x := by
  rw [e_add]
  have hk : e (k : ℝ) = 1 := by
    rw [e_eq_exp_I_mul, mul_comm Complex.I, Complex.exp_mul_I]
    have hcos : Real.cos (2 * Real.pi * (k : ℝ)) = 1 := by
      have : 2 * Real.pi * (k : ℝ) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    have hsin : Real.sin (2 * Real.pi * (k : ℝ)) = 0 := by
      have : 2 * Real.pi * (k : ℝ) = 0 + (k : ℝ) * (2 * Real.pi) := by ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_zero]
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, hcos, hsin]
    simp
  rw [hk, mul_one]

lemma norm_e_sub_one_le_two (x : ℝ) : ‖e x - 1‖ ≤ 2 := by
  calc ‖e x - 1‖ ≤ ‖e x‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 1 + 1 := by rw [norm_e, norm_one]
    _ = 2 := by norm_num

lemma norm_e_sub_one_le (x : ℝ) : ‖e x - 1‖ ≤ 2 * Real.pi * |x| := by
  rw [e_eq_exp_I_mul]
  have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * x)
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2),
    abs_of_pos Real.pi_pos] at h
  exact h

/-- Half of the periodized second Bernoulli polynomial: `P₂(x) = B₂({x}) / 2`. -/
noncomputable def P2 (x : ℝ) : ℝ := (Int.fract x ^ 2 - Int.fract x + 1 / 6) / 2

/-- Short-interval average of `ψ`: `(P₂(z + δ) - P₂(z)) / δ = (1/δ) ∫_0^δ ψ(z + t) dt`. -/
noncomputable def smoothPsi (δ z : ℝ) : ℝ := (P2 (z + δ) - P2 z) / δ

lemma fract_add_of_lt_one {z δ : ℝ} (hδ0 : 0 ≤ δ) (h : Int.fract z + δ < 1) :
    Int.fract (z + δ) = Int.fract z + δ := by
  have h0 : 0 ≤ Int.fract z + δ := add_nonneg (Int.fract_nonneg z) hδ0
  have hfl : ⌊z + δ⌋ = ⌊z⌋ := by
    rw [Int.floor_eq_iff]
    have hfz : Int.fract z = z - ⌊z⌋ := rfl
    constructor <;> linarith
  change z + δ - ⌊z + δ⌋ = z - ⌊z⌋ + δ
  rw [hfl]
  ring

lemma fract_add_of_ge_one {z δ : ℝ} (hδ1 : δ ≤ 1) (h : 1 ≤ Int.fract z + δ) :
    Int.fract (z + δ) = Int.fract z + δ - 1 := by
  have hlt : Int.fract z < 1 := Int.fract_lt_one z
  have hfl : ⌊z + δ⌋ = ⌊z⌋ + 1 := by
    rw [Int.floor_eq_iff]
    have hfz : Int.fract z = z - ⌊z⌋ := rfl
    push_cast
    constructor <;> linarith
  change z + δ - ⌊z + δ⌋ = z - ⌊z⌋ + δ - 1
  rw [hfl]
  push_cast
  ring

lemma smoothPsi_sub_le_psi {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ) :
    smoothPsi δ z - δ / 2 ≤ psi z := by
  unfold smoothPsi P2 psi
  by_cases h : Int.fract z + δ < 1
  · rw [fract_add_of_lt_one hδ0.le h]
    have hne : δ ≠ 0 := hδ0.ne'
    have heq : (((Int.fract z + δ) ^ 2 - (Int.fract z + δ) + 1 / 6) / 2 -
        (Int.fract z ^ 2 - Int.fract z + 1 / 6) / 2) / δ - δ / 2 = Int.fract z - 1 / 2 := by
      field_simp
      ring
    linarith
  · push Not at h
    rw [fract_add_of_ge_one hδ1 h]
    have hne : δ ≠ 0 := hδ0.ne'
    have heq : (((Int.fract z + δ - 1) ^ 2 - (Int.fract z + δ - 1) + 1 / 6) / 2 -
        (Int.fract z ^ 2 - Int.fract z + 1 / 6) / 2) / δ - δ / 2 =
        Int.fract z - 1 / 2 - (Int.fract z + δ - 1) / δ := by
      field_simp
      ring
    rw [heq]
    have hnonneg : 0 ≤ (Int.fract z + δ - 1) / δ := div_nonneg (by linarith) hδ0.le
    linarith

lemma psi_le_smoothPsi_add {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (z : ℝ) :
    psi z ≤ smoothPsi δ (z - δ) + δ / 2 := by
  unfold smoothPsi P2 psi
  have hsub : z - δ + δ = z := sub_add_cancel z δ
  rw [hsub]
  set r := Int.fract (z - δ)
  by_cases h : r + δ < 1
  · have hfz : Int.fract z = r + δ := by
      rw [← hsub]
      exact fract_add_of_lt_one hδ0.le h
    rw [hfz]
    have hne : δ ≠ 0 := hδ0.ne'
    have heq : (((r + δ) ^ 2 - (r + δ) + 1 / 6) / 2 -
        (r ^ 2 - r + 1 / 6) / 2) / δ + δ / 2 = r + δ - 1 / 2 := by
      field_simp
      ring
    linarith
  · push Not at h
    have hfz : Int.fract z = r + δ - 1 := by
      rw [← hsub]
      exact fract_add_of_ge_one hδ1 h
    have hr1 : r < 1 := Int.fract_lt_one (z - δ)
    rw [hfz]
    have hne : δ ≠ 0 := hδ0.ne'
    have heq : (((r + δ - 1) ^ 2 - (r + δ - 1) + 1 / 6) / 2 -
        (r ^ 2 - r + 1 / 6) / 2) / δ + δ / 2 =
        (r + δ - 1 - 1 / 2) + (1 - r) / δ := by
      field_simp
      ring
    rw [heq]
    have hnonneg : 0 ≤ (1 - r) / δ := div_nonneg (by linarith) hδ0.le
    linarith

lemma hasSum_P2 (x : ℝ) :
    HasSum (fun q : ℕ => (1 / (2 * Real.pi ^ 2)) * ((1 / (q : ℝ) ^ 2) *
      Real.cos (2 * Real.pi * q * x))) (P2 x) := by
  have hx : Int.fract x ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
  have hbase := hasSum_one_div_nat_pow_mul_cos (k := 1) one_ne_zero hx
  have hcos : ∀ q : ℕ, Real.cos (2 * Real.pi * (q : ℝ) * Int.fract x) =
      Real.cos (2 * Real.pi * (q : ℝ) * x) := by
    intro q
    have hdiff : 2 * Real.pi * (q : ℝ) * x =
        2 * Real.pi * (q : ℝ) * Int.fract x + (q * ⌊x⌋ : ℤ) * (2 * Real.pi) := by
      change 2 * Real.pi * (q : ℝ) * x =
        2 * Real.pi * (q : ℝ) * (x - ⌊x⌋) + ((q : ℤ) * ⌊x⌋ : ℤ) * (2 * Real.pi)
      push_cast
      ring
    rw [hdiff, Real.cos_add_int_mul_two_pi]
  have hbern : (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract x) =
      Int.fract x ^ 2 - Int.fract x + 1 / 6 := by
    have := bernoulliFun_two (Int.fract x)
    unfold bernoulliFun at this
    simpa [one_div] using this
  have hscaled := hbase.mul_left (1 / (2 * Real.pi ^ 2))
  have hval : 1 / (2 * Real.pi ^ 2) *
      ((-1 : ℝ) ^ (1 + 1) * (2 * Real.pi) ^ (2 * 1) / 2 / ↑(2 * 1).factorial *
        (Polynomial.map (algebraMap ℚ ℝ) (Polynomial.bernoulli (2 * 1))).eval (Int.fract x)) =
      P2 x := by
    rw [hbern]
    unfold P2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    norm_num [Nat.factorial]
    field_simp
  rw [← hval]
  refine hscaled.congr_fun fun q => ?_
  rw [hcos q]

/-- The `q`-th Fourier coefficient of `smoothPsi δ`. -/
noncomputable def smoothCoeff (δ : ℝ) (q : ℕ) : ℂ :=
  if q = 0 then 0 else (e (q * δ) - 1) / (2 * Real.pi ^ 2 * δ * (q : ℂ) ^ 2)

lemma hasSum_smoothPsi {δ : ℝ} (hδ : 0 < δ) (z : ℝ) :
    HasSum (fun q : ℕ => (smoothCoeff δ q * e ((q : ℝ) * z)).re) (smoothPsi δ z) := by
  have h1 := hasSum_P2 (z + δ)
  have h2 := hasSum_P2 z
  have hsub := (h1.sub h2).div_const δ
  refine hsub.congr_fun fun q => ?_
  by_cases hq : q = 0
  · subst hq
    simp [smoothCoeff]
  · simp only [smoothCoeff, if_neg hq]
    have hnum : ((e ((q : ℝ) * δ) - 1) * e ((q : ℝ) * z)).re =
        Real.cos (2 * Real.pi * q * (z + δ)) - Real.cos (2 * Real.pi * q * z) := by
      rw [sub_mul, one_mul, ← e_add, Complex.sub_re, e_re, e_re]
      congr 2 <;> ring
    have hden : (2 * (Real.pi : ℂ) ^ 2 * (δ : ℂ) * (q : ℂ) ^ 2) =
        ((2 * Real.pi ^ 2 * δ * (q : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast
      ring
    rw [div_mul_eq_mul_div, hden, Complex.div_ofReal_re, hnum]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hq' : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq
    have hδ' : δ ≠ 0 := hδ.ne'
    field_simp

lemma norm_smoothCoeff_le {δ : ℝ} (hδ : 0 < δ) {q : ℕ} (hq : 1 ≤ q) :
    ‖smoothCoeff δ q‖ ≤ min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) := by
  have hq0 : q ≠ 0 := by omega
  have hqr : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
  simp only [smoothCoeff, if_neg hq0, norm_div]
  have hden : ‖(2 : ℂ) * (Real.pi : ℂ) ^ 2 * (δ : ℂ) * (q : ℂ) ^ 2‖ =
      2 * Real.pi ^ 2 * δ * (q : ℝ) ^ 2 := by
    have : (2 : ℂ) * (Real.pi : ℂ) ^ 2 * (δ : ℂ) * (q : ℂ) ^ 2 =
        ((2 * Real.pi ^ 2 * δ * (q : ℝ) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  rw [hden]
  apply le_min
  · calc ‖e ((q : ℝ) * δ) - 1‖ / (2 * Real.pi ^ 2 * δ * (q : ℝ) ^ 2)
        ≤ (2 * Real.pi * |(q : ℝ) * δ|) / (2 * Real.pi ^ 2 * δ * (q : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (norm_e_sub_one_le _) (by positivity)
      _ = (2 * Real.pi * ((q : ℝ) * δ)) / (2 * Real.pi ^ 2 * δ * (q : ℝ) ^ 2) := by
          rw [abs_of_pos (by positivity)]
      _ = 1 / (Real.pi * (q : ℝ)) := by field_simp
      _ ≤ 1 / (q : ℝ) := by
          gcongr
          nlinarith
  · calc ‖e ((q : ℝ) * δ) - 1‖ / (2 * Real.pi ^ 2 * δ * (q : ℝ) ^ 2)
        ≤ 2 / (2 * Real.pi ^ 2 * δ * (q : ℝ) ^ 2) :=
          div_le_div_of_nonneg_right (norm_e_sub_one_le_two _) (by positivity)
      _ = 1 / (Real.pi ^ 2 * (δ * (q : ℝ) ^ 2)) := by field_simp
      _ ≤ 1 / (δ * (q : ℝ) ^ 2) := by
          have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by nlinarith
          exact one_div_le_one_div_of_le (by positivity)
            (by nlinarith [mul_pos hδ (sq_pos_of_pos hqr)])

lemma abs_sum_smoothPsi_le {ι : Type*} (S : Finset ι) (f : ι → ℝ) {δ : ℝ} (hδ : 0 < δ)
    {M : ℕ → ℝ} (hM : ∀ q : ℕ, 1 ≤ q → ‖∑ i ∈ S, e ((q : ℝ) * f i)‖ ≤ M q)
    (hM_sum : Summable (fun q : ℕ =>
      if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q)) :
    |∑ i ∈ S, smoothPsi δ (f i)| ≤
      ∑' q : ℕ, if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q := by
  have hsum : HasSum (fun q : ℕ => ∑ i ∈ S, (smoothCoeff δ q * e ((q : ℝ) * f i)).re)
      (∑ i ∈ S, smoothPsi δ (f i)) :=
    hasSum_sum fun i _ => hasSum_smoothPsi hδ (f i)
  have hterm : ∀ q : ℕ,
      |∑ i ∈ S, (smoothCoeff δ q * e ((q : ℝ) * f i)).re| ≤
        if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q := by
    intro q
    by_cases hq : q = 0
    · subst hq
      simp [smoothCoeff]
    · simp only [if_neg hq]
      have hre : ∑ i ∈ S, (smoothCoeff δ q * e ((q : ℝ) * f i)).re =
          (smoothCoeff δ q * ∑ i ∈ S, e ((q : ℝ) * f i)).re := by
        rw [Finset.mul_sum, Complex.re_sum]
      rw [hre]
      have hq1 : 1 ≤ q := Nat.one_le_iff_ne_zero.mpr hq
      calc |(smoothCoeff δ q * ∑ i ∈ S, e ((q : ℝ) * f i)).re|
          ≤ ‖smoothCoeff δ q * ∑ i ∈ S, e ((q : ℝ) * f i)‖ := Complex.abs_re_le_norm _
        _ = ‖smoothCoeff δ q‖ * ‖∑ i ∈ S, e ((q : ℝ) * f i)‖ := norm_mul _ _
        _ ≤ min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q :=
            mul_le_mul (norm_smoothCoeff_le hδ hq1) (hM q hq1) (norm_nonneg _)
              (le_min (by positivity) (by positivity))
  have habs_sum : Summable (fun q : ℕ => |∑ i ∈ S, (smoothCoeff δ q * e ((q : ℝ) * f i)).re|) :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _) hterm hM_sum
  calc |∑ i ∈ S, smoothPsi δ (f i)|
      = ‖∑' q : ℕ, ∑ i ∈ S, (smoothCoeff δ q * e ((q : ℝ) * f i)).re‖ := by
        rw [hsum.tsum_eq, Real.norm_eq_abs]
    _ ≤ ∑' q : ℕ, ‖∑ i ∈ S, (smoothCoeff δ q * e ((q : ℝ) * f i)).re‖ :=
        norm_tsum_le_tsum_norm (by simpa only [Real.norm_eq_abs] using habs_sum)
    _ = ∑' q : ℕ, |∑ i ∈ S, (smoothCoeff δ q * e ((q : ℝ) * f i)).re| := by
        simp only [Real.norm_eq_abs]
    _ ≤ ∑' q : ℕ, if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q :=
        habs_sum.tsum_le_tsum hterm hM_sum

/-- Main smoothing reduction: bounds a finite sawtooth sum by `|S| δ / 2` plus a weighted
series of exponential sums. -/
lemma abs_sum_psi_le_of_exp_bound {ι : Type*} (S : Finset ι) (f : ι → ℝ)
    {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    {M : ℕ → ℝ} (hM : ∀ q : ℕ, 1 ≤ q → ‖∑ i ∈ S, e ((q : ℝ) * f i)‖ ≤ M q)
    (hM_sum : Summable (fun q : ℕ =>
      if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q)) :
    |∑ i ∈ S, psi (f i)| ≤ (S.card : ℝ) * (δ / 2) +
      ∑' q : ℕ, if q = 0 then (0 : ℝ) else min (1 / (q : ℝ)) (1 / (δ * (q : ℝ) ^ 2)) * M q := by
  have h1 := abs_sum_smoothPsi_le S f hδ0 hM hM_sum
  have hM_shift : ∀ q : ℕ, 1 ≤ q → ‖∑ i ∈ S, e ((q : ℝ) * (f i - δ))‖ ≤ M q := by
    intro q hq
    have hfac : ∑ i ∈ S, e ((q : ℝ) * (f i - δ)) =
        e (-((q : ℝ) * δ)) * ∑ i ∈ S, e ((q : ℝ) * f i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_sub, e_sub, mul_comm]
    rw [hfac, norm_mul, norm_e, one_mul]
    exact hM q hq
  have h2 := abs_sum_smoothPsi_le S (fun i => f i - δ) hδ0 hM_shift hM_sum
  have hlo : ∑ i ∈ S, smoothPsi δ (f i) - (S.card : ℝ) * (δ / 2) ≤ ∑ i ∈ S, psi (f i) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ S) => smoothPsi_sub_le_psi hδ0 hδ1 (f i)
    simp only [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at this
    exact this
  have hhi : ∑ i ∈ S, psi (f i) ≤ ∑ i ∈ S, smoothPsi δ (f i - δ) + (S.card : ℝ) * (δ / 2) := by
    have := Finset.sum_le_sum fun i (_ : i ∈ S) => psi_le_smoothPsi_add hδ0 hδ1 (f i)
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at this
    exact this
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith

end LatticeDisk.Sawtooth
