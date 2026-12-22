import LatticeDisk.Sawtooth.Smoothing

/-!
# Kusmin–Landau inequality and discrete van der Corput second-derivative test

We prove the Kusmin–Landau first-derivative exponential sum bound by elementary summation
by parts, and deduce the discrete van der Corput second-derivative bound for sequences with
strictly decreasing first differences bounded away from zero.
-/

namespace LatticeDisk.Sawtooth

open Real Complex

/-- Helper weight `α(x) = 1/2 + (i/2) cot(πx)`, which equals `(1 - e(x))⁻¹`. -/
noncomputable def klWeight (x : ℝ) : ℂ :=
  (1 / 2 : ℂ) + (Complex.I / 2) * ((Real.cos (Real.pi * x) / Real.sin (Real.pi * x) : ℝ) : ℂ)

lemma klWeight_re (x : ℝ) : (klWeight x).re = 1 / 2 := by
  unfold klWeight
  rw [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  have h1 : ((1 / 2 : ℂ) : ℂ).re = 1 / 2 := by norm_num
  have h2 : (Complex.I / 2).re = 0 := by simp [div_eq_mul_inv]
  rw [h1, h2]
  ring

lemma klWeight_im (x : ℝ) :
    (klWeight x).im = Real.cos (Real.pi * x) / Real.sin (Real.pi * x) / 2 := by
  unfold klWeight
  rw [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  have h1 : ((1 / 2 : ℂ) : ℂ).im = 0 := by norm_num
  have h2 : (Complex.I / 2).im = 1 / 2 := by simp [div_eq_mul_inv]
  rw [h1, h2]
  ring

lemma klWeight_mul_one_sub_e {x : ℝ} (hsin : Real.sin (Real.pi * x) ≠ 0) :
    klWeight x * (1 - e x) = 1 := by
  have hcos2 : Real.cos (2 * Real.pi * x) = 1 - 2 * Real.sin (Real.pi * x) ^ 2 := by
    have h1 : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [h1, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq (Real.pi * x)]
  have hsin2 : Real.sin (2 * Real.pi * x) = 2 * Real.sin (Real.pi * x) * Real.cos (Real.pi * x) := by
    have h1 : 2 * Real.pi * x = 2 * (Real.pi * x) := by ring
    rw [h1, Real.sin_two_mul]
  have hsc : Real.sin (Real.pi * x) ^ 2 + Real.cos (Real.pi * x) ^ 2 = 1 :=
    Real.sin_sq_add_cos_sq (Real.pi * x)
  apply Complex.ext
  · rw [Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      klWeight_re, klWeight_im, e_re, e_im, hcos2, hsin2]
    field_simp [hsin]
    linear_combination 2 * Real.sin (Real.pi * x) * hsc
  · rw [Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      klWeight_re, klWeight_im, e_re, e_im, hcos2, hsin2]
    field_simp [hsin]
    ring

lemma norm_klWeight {x : ℝ} (hsin : Real.sin (Real.pi * x) ≠ 0) :
    ‖klWeight x‖ = 1 / (2 * |Real.sin (Real.pi * x)|) := by
  have hpos : 0 < |Real.sin (Real.pi * x)| := abs_pos.mpr hsin
  have hsq : ‖klWeight x‖ ^ 2 = (1 / (2 * |Real.sin (Real.pi * x)|)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, klWeight_re, klWeight_im]
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
    rw [div_pow, one_pow, mul_pow, sq_abs]
    field_simp [hsin]
    nlinarith [hsc]
  have h1 : 0 ≤ ‖klWeight x‖ := norm_nonneg _
  have h2 : 0 ≤ 1 / (2 * |Real.sin (Real.pi * x)|) := by positivity
  nlinarith [sq_nonneg (‖klWeight x‖ - 1 / (2 * |Real.sin (Real.pi * x)|))]

lemma norm_klWeight_sub (x y : ℝ) :
    ‖klWeight y - klWeight x‖ =
      |Real.cos (Real.pi * y) / Real.sin (Real.pi * y) -
        Real.cos (Real.pi * x) / Real.sin (Real.pi * x)| / 2 := by
  have hre : (klWeight y - klWeight x).re = 0 := by
    rw [Complex.sub_re, klWeight_re, klWeight_re, sub_self]
  have him : (klWeight y - klWeight x).im =
      (Real.cos (Real.pi * y) / Real.sin (Real.pi * y) -
        Real.cos (Real.pi * x) / Real.sin (Real.pi * x)) / 2 := by
    rw [Complex.sub_im, klWeight_im, klWeight_im]
    ring
  have hsq : ‖klWeight y - klWeight x‖ ^ 2 =
      (|Real.cos (Real.pi * y) / Real.sin (Real.pi * y) -
        Real.cos (Real.pi * x) / Real.sin (Real.pi * x)| / 2) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hre, him, div_pow, sq_abs]
    ring
  have h1 : 0 ≤ ‖klWeight y - klWeight x‖ := norm_nonneg _
  have h2 : 0 ≤ |Real.cos (Real.pi * y) / Real.sin (Real.pi * y) -
      Real.cos (Real.pi * x) / Real.sin (Real.pi * x)| / 2 := by positivity
  nlinarith

lemma cos_div_sin_add_int_mul_pi (a : ℝ) (k : ℤ) :
    Real.cos (a + (k : ℝ) * Real.pi) / Real.sin (a + (k : ℝ) * Real.pi) =
      Real.cos a / Real.sin a := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have h : a + ((n : ℝ) + 1) * Real.pi = (a + (n : ℝ) * Real.pi) + Real.pi := by ring
    rw [h, Real.cos_add_pi, Real.sin_add_pi, neg_div_neg_eq, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have h : a + (-(n : ℝ) - 1) * Real.pi = (a + (-(n : ℝ)) * Real.pi) - Real.pi := by ring
    rw [h, Real.cos_sub_pi, Real.sin_sub_pi, neg_div_neg_eq, ih]

lemma abs_sin_add_int_mul_pi (a : ℝ) (k : ℤ) :
    |Real.sin (a + (k : ℝ) * Real.pi)| = |Real.sin a| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    push_cast at ih ⊢
    have h : a + ((n : ℝ) + 1) * Real.pi = (a + (n : ℝ) * Real.pi) + Real.pi := by ring
    rw [h, Real.sin_add_pi, abs_neg, ih]
  | pred n ih =>
    push_cast at ih ⊢
    have h : a + (-(n : ℝ) - 1) * Real.pi = (a + (-(n : ℝ)) * Real.pi) - Real.pi := by ring
    rw [h, Real.sin_sub_pi, abs_neg, ih]

lemma two_mul_le_sin_pi_mul {u θ : ℝ} (hθ0 : 0 ≤ θ) (hu1 : θ ≤ u) (hu2 : u ≤ 1 - θ) :
    2 * θ ≤ Real.sin (Real.pi * u) := by
  by_cases h : u ≤ 1 / 2
  · have h1 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le (by linarith)
    have h2 : Real.pi * u ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h1 h2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi * u) = 2 * u := by field_simp
    linarith
  · push Not at h
    have h1 : 0 ≤ Real.pi * (1 - u) := by nlinarith [Real.pi_pos]
    have h2 : Real.pi * (1 - u) ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
    have hsin := Real.mul_le_sin h1 h2
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have heq : 2 / Real.pi * (Real.pi * (1 - u)) = 2 * (1 - u) := by field_simp
    have hsym : Real.sin (Real.pi * u) = Real.sin (Real.pi * (1 - u)) := by
      have : Real.pi * (1 - u) = Real.pi - Real.pi * u := by ring
      rw [this, Real.sin_pi_sub]
    linarith

lemma cot_pi_anti {u v : ℝ} (hu0 : 0 < u) (huv : u ≤ v) (hv1 : v < 1) :
    Real.cos (Real.pi * v) / Real.sin (Real.pi * v) ≤
      Real.cos (Real.pi * u) / Real.sin (Real.pi * u) := by
  have hsu : 0 < Real.sin (Real.pi * u) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have hsv : 0 < Real.sin (Real.pi * v) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
  rw [sub_nonneg.symm]
  have hdiff : Real.cos (Real.pi * u) / Real.sin (Real.pi * u) -
      Real.cos (Real.pi * v) / Real.sin (Real.pi * v) =
      Real.sin (Real.pi * v - Real.pi * u) / (Real.sin (Real.pi * u) * Real.sin (Real.pi * v)) := by
    rw [Real.sin_sub]
    field_simp [hsu.ne', hsv.ne']
  rw [hdiff]
  refine div_nonneg ?_ (mul_pos hsu hsv).le
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])

/-- Summation by parts on an integer interval `Finset.Icc c d`. -/
lemma sum_by_parts_Icc (a u : ℤ → ℂ) {c d : ℤ} (hcd : c ≤ d) :
    ∑ n ∈ Finset.Icc c d, a n * (u n - u (n + 1)) =
      a c * u c - a d * u (d + 1) +
        ∑ n ∈ Finset.Icc (c + 1) d, (a n - a (n - 1)) * u n := by
  induction d, hcd using Int.leInduction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have hemp : Finset.Icc (c + 1) c = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, add_zero]
    ring
  | succ k hck ih =>
    have h1 : Finset.Icc c (k + 1) = insert (k + 1) (Finset.Icc c k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h1_not : k + 1 ∉ Finset.Icc c k := by simp only [Finset.mem_Icc]; omega
    have h2 : Finset.Icc (c + 1) (k + 1) = insert (k + 1) (Finset.Icc (c + 1) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2_not : k + 1 ∉ Finset.Icc (c + 1) k := by simp only [Finset.mem_Icc]; omega
    rw [h1, Finset.sum_insert h1_not, ih, h2, Finset.sum_insert h2_not]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    ring

/-- Telescoping sum on `Finset.Icc (c + 1) d`. -/
lemma sum_sub_pred_Icc (h : ℤ → ℝ) {c d : ℤ} (hcd : c ≤ d) :
    ∑ n ∈ Finset.Icc (c + 1) d, (h n - h (n - 1)) = h d - h c := by
  induction d, hcd using Int.leInduction with
  | base =>
    have hemp : Finset.Icc (c + 1) c = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty, sub_self]
  | succ k hck ih =>
    have h2 : Finset.Icc (c + 1) (k + 1) = insert (k + 1) (Finset.Icc (c + 1) k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have h2_not : k + 1 ∉ Finset.Icc (c + 1) k := by simp only [Finset.mem_Icc]; omega
    rw [h2, Finset.sum_insert h2_not, ih]
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    ring

/-- Kusmin–Landau inequality for a block with antitone first differences in `[k + θ, k + 1 - θ]`. -/
theorem kusmin_landau (g : ℤ → ℝ) {c d k : ℤ} {θ : ℝ}
    (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1 / 2)
    (hbound : ∀ n ∈ Finset.Icc c d,
      (k : ℝ) + θ ≤ g (n + 1) - g n ∧ g (n + 1) - g n ≤ (k : ℝ) + 1 - θ)
    (hanti : ∀ n ∈ Finset.Ico c d, g (n + 2) - g (n + 1) ≤ g (n + 1) - g n) :
    ‖∑ n ∈ Finset.Icc c d, e (g n)‖ ≤ 1 / θ := by
  by_cases hcd : c ≤ d
  · set Δ : ℤ → ℝ := fun n => g (n + 1) - g n
    set a : ℤ → ℂ := fun n => klWeight (Δ n)
    set u : ℤ → ℂ := fun n => e (g n)
    have hsin_ge : ∀ n ∈ Finset.Icc c d, 2 * θ ≤ |Real.sin (Real.pi * Δ n)| := by
      intro n hn
      obtain ⟨hlo, hhi⟩ := hbound n hn
      have harg : Real.pi * Δ n = Real.pi * (Δ n - (k : ℝ)) + (k : ℝ) * Real.pi := by ring
      rw [harg, abs_sin_add_int_mul_pi]
      have hlo' : (k : ℝ) + θ ≤ Δ n := hlo
      have hhi' : Δ n ≤ (k : ℝ) + 1 - θ := hhi
      have hge := two_mul_le_sin_pi_mul (u := Δ n - (k : ℝ)) hθ0.le (by linarith) (by linarith)
      rw [abs_of_nonneg (by linarith)]
      exact hge
    have hsin_ne : ∀ n ∈ Finset.Icc c d, Real.sin (Real.pi * Δ n) ≠ 0 := by
      intro n hn
      have hge := hsin_ge n hn
      exact abs_pos.mp (by linarith)
    have hterm : ∀ n ∈ Finset.Icc c d, u n = a n * (u n - u (n + 1)) := by
      intro n hn
      have hdiff : u n - u (n + 1) = u n * (1 - e (Δ n)) := by
        show e (g n) - e (g (n + 1)) = e (g n) * (1 - e (g (n + 1) - g n))
        rw [mul_sub, mul_one, ← e_add]
        congr 2
        ring
      rw [hdiff, ← mul_assoc, mul_comm (a n) (u n), mul_assoc,
        klWeight_mul_one_sub_e (hsin_ne n hn), mul_one]
    have hrewrite : ∑ n ∈ Finset.Icc c d, u n =
        a c * u c - a d * u (d + 1) +
          ∑ n ∈ Finset.Icc (c + 1) d, (a n - a (n - 1)) * u n := by
      rw [Finset.sum_congr rfl hterm]
      exact sum_by_parts_Icc a u hcd
    set cotVal : ℤ → ℝ := fun n => Real.cos (Real.pi * Δ n) / Real.sin (Real.pi * Δ n)
    have hcot_eq : ∀ n ∈ Finset.Icc c d,
        cotVal n = Real.cos (Real.pi * (Δ n - (k : ℝ))) / Real.sin (Real.pi * (Δ n - (k : ℝ))) := by
      intro n _
      dsimp only [cotVal]
      have harg : Real.pi * Δ n = Real.pi * (Δ n - (k : ℝ)) + (k : ℝ) * Real.pi := by ring
      rw [harg, cos_div_sin_add_int_mul_pi]
    have hcot_mono : ∀ n ∈ Finset.Icc (c + 1) d, cotVal (n - 1) ≤ cotVal n := by
      intro n hn
      have hn1 : n ∈ Finset.Icc c d := by
        simp only [Finset.mem_Icc] at hn ⊢; omega
      have hn0 : n - 1 ∈ Finset.Icc c d := by
        simp only [Finset.mem_Icc] at hn ⊢; omega
      have hn_ico : n - 1 ∈ Finset.Ico c d := by
        simp only [Finset.mem_Icc, Finset.mem_Ico] at hn ⊢; omega
      have hle : Δ n ≤ Δ (n - 1) := by
        have := hanti (n - 1) hn_ico
        have h1 : n - 1 + 2 = n + 1 := by omega
        have h2 : n - 1 + 1 = n := by omega
        rw [h1, h2] at this
        dsimp only [Δ]
        rw [h2]
        exact this
      rw [hcot_eq n hn1, hcot_eq (n - 1) hn0]
      obtain ⟨hlo_n, _⟩ := hbound n hn1
      obtain ⟨_, hhi_0⟩ := hbound (n - 1) hn0
      exact cot_pi_anti (by linarith) (by linarith) (by linarith)
    have hcot_abs : ∀ n ∈ Finset.Icc c d, |cotVal n| ≤ 1 / (2 * θ) := by
      intro n hn
      dsimp only [cotVal]
      rw [abs_div]
      calc |Real.cos (Real.pi * Δ n)| / |Real.sin (Real.pi * Δ n)|
          ≤ 1 / |Real.sin (Real.pi * Δ n)| :=
            div_le_div_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
        _ ≤ 1 / (2 * θ) :=
            one_div_le_one_div_of_le (by positivity) (hsin_ge n hn)
    have ha_bound : ∀ n ∈ Finset.Icc c d, ‖a n‖ ≤ 1 / (4 * θ) := by
      intro n hn
      dsimp only [a]
      rw [norm_klWeight (hsin_ne n hn)]
      have hge := hsin_ge n hn
      have hpos : 0 < 4 * θ := by positivity
      calc 1 / (2 * |Real.sin (Real.pi * Δ n)|)
          ≤ 1 / (2 * (2 * θ)) := one_div_le_one_div_of_le (by positivity) (by linarith)
        _ = 1 / (4 * θ) := by ring
    have hsum_diff : ∑ n ∈ Finset.Icc (c + 1) d, ‖(a n - a (n - 1)) * u n‖ ≤ 1 / (2 * θ) := by
      have hstep : ∀ n ∈ Finset.Icc (c + 1) d,
          ‖(a n - a (n - 1)) * u n‖ = (cotVal n - cotVal (n - 1)) / 2 := by
        intro n hn
        rw [norm_mul, norm_e, mul_one]
        dsimp only [a]
        rw [norm_klWeight_sub, abs_of_nonneg (sub_nonneg.mpr (hcot_mono n hn))]
      rw [Finset.sum_congr rfl hstep, ← Finset.sum_div, sum_sub_pred_Icc cotVal hcd]
      have hc := hcot_abs c (Finset.left_mem_Icc.mpr hcd)
      have hd := hcot_abs d (Finset.right_mem_Icc.mpr hcd)
      rw [abs_le] at hc hd
      linarith
    calc ‖∑ n ∈ Finset.Icc c d, u n‖
        = ‖a c * u c - a d * u (d + 1) +
            ∑ n ∈ Finset.Icc (c + 1) d, (a n - a (n - 1)) * u n‖ := by rw [hrewrite]
      _ ≤ ‖a c * u c - a d * u (d + 1)‖ +
            ‖∑ n ∈ Finset.Icc (c + 1) d, (a n - a (n - 1)) * u n‖ := norm_add_le _ _
      _ ≤ (‖a c * u c‖ + ‖a d * u (d + 1)‖) +
            ∑ n ∈ Finset.Icc (c + 1) d, ‖(a n - a (n - 1)) * u n‖ := by
          gcongr
          · exact norm_sub_le _ _
          · exact norm_sum_le _ _
      _ = ‖a c‖ + ‖a d‖ + ∑ n ∈ Finset.Icc (c + 1) d, ‖(a n - a (n - 1)) * u n‖ := by
          simp only [norm_mul, u, norm_e, mul_one]
      _ ≤ 1 / (4 * θ) + 1 / (4 * θ) + 1 / (2 * θ) := by
          linarith [ha_bound c (Finset.left_mem_Icc.mpr hcd),
            ha_bound d (Finset.right_mem_Icc.mpr hcd), hsum_diff]
      _ = 1 / θ := by field_simp; ring
  · have hemp : Finset.Icc c d = ∅ := Finset.Icc_eq_empty hcd
    rw [hemp, Finset.sum_empty, norm_zero]
    positivity

/-- A nonempty order-convex `Finset ℤ` is a closed interval `Finset.Icc`. -/
lemma finset_eq_Icc_of_convex {T : Finset ℤ} (hT : T.Nonempty)
    (hconv : ∀ x ∈ T, ∀ y ∈ T, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ T) :
    T = Finset.Icc (T.min' hT) (T.max' hT) := by
  ext z
  simp only [Finset.mem_Icc]
  constructor
  · intro hz
    exact ⟨Finset.min'_le T z hz, Finset.le_max' T z hz⟩
  · rintro ⟨hlo, hhi⟩
    exact hconv (T.min' hT) (Finset.min'_mem T hT) (T.max' hT) (Finset.max'_mem T hT) z hlo hhi

/-- Antitone step bound: if `Δ n - Δ (n+1) ≥ λ` for all `n ∈ [a, b-2]`, then for `x ≤ y`
in `[a, b-1]`, `Δ x - Δ y ≥ (y - x) * λ`. -/
lemma diff_ge_mul_of_step {Δ : ℤ → ℝ} {a b : ℤ} {lam : ℝ}
    (hstep : ∀ n ∈ Finset.Icc a (b - 2), lam ≤ Δ n - Δ (n + 1))
    {x y : ℤ} (hx : a ≤ x) (hxy : x ≤ y) (hy : y ≤ b - 1) :
    ((y - x : ℤ) : ℝ) * lam ≤ Δ x - Δ y := by
  induction y, hxy using Int.leInduction with
  | base => simp
  | succ m hxm ih =>
    have hm_le : m ≤ b - 1 := by omega
    have hprev := ih hm_le
    have hm_mem : m ∈ Finset.Icc a (b - 2) := by
      simp only [Finset.mem_Icc]; omega
    have hsm := hstep m hm_mem
    push_cast at hprev ⊢
    linarith

/-- Discrete van der Corput second-derivative test via Kusmin–Landau. -/
theorem van_der_corput_discrete (g : ℤ → ℝ) {a b : ℤ} {lam L : ℝ}
    (hab : a + 1 ≤ b) (hlam0 : 0 < lam) (hlam1 : lam < 1 / 4) (_hL0 : 0 ≤ L)
    (hstep : ∀ n ∈ Finset.Icc a (b - 2),
      lam ≤ (g (n + 1) - g n) - (g (n + 2) - g (n + 1)))
    (hspan : (g (a + 1) - g a) - (g b - g (b - 1)) ≤ L) :
    ‖∑ n ∈ Finset.Icc a b, e (g n)‖ ≤ (5 * L + 11) / Real.sqrt lam := by
  set Δ : ℤ → ℝ := fun n => g (n + 1) - g n
  have hstep_Δ : ∀ n ∈ Finset.Icc a (b - 2), lam ≤ Δ n - Δ (n + 1) := by
    intro n hn
    dsimp only [Δ]
    rw [show n + 1 + 1 = n + 2 by omega]
    exact hstep n hn
  have hanti : ∀ {x y : ℤ}, a ≤ x → x ≤ y → y ≤ b - 1 → Δ y ≤ Δ x := by
    intro x y hx hxy hy
    have h := diff_ge_mul_of_step hstep_Δ hx hxy hy
    have hnonneg : (0 : ℝ) ≤ ((y - x : ℤ) : ℝ) * lam := by
      have : (0 : ℝ) ≤ ((y - x : ℤ) : ℝ) := by exact_mod_cast (show (0 : ℤ) ≤ y - x by omega)
      exact mul_nonneg this hlam0.le
    linarith
  set θ : ℝ := Real.sqrt lam
  have hθ0 : 0 < θ := Real.sqrt_pos.mpr hlam0
  have hθ_lt : θ < 1 / 2 := by
    have : Real.sqrt lam < Real.sqrt (1 / 4) := Real.sqrt_lt_sqrt hlam0.le hlam1
    have hsq : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  set S : Finset ℤ := Finset.Icc a (b - 1)
  set φ : ℤ → ℤ := fun n => ⌊Δ n + 1 / 2⌋
  set kmin : ℤ := ⌊Δ (b - 1) + 1 / 2⌋
  set kmax : ℤ := ⌊Δ a + 1 / 2⌋
  have hmaps : ∀ n ∈ S, φ n ∈ Finset.Icc kmin kmax := by
    intro n hn
    simp only [S, Finset.mem_Icc] at hn
    simp only [Finset.mem_Icc, φ, kmin, kmax]
    exact ⟨Int.floor_mono (by linarith [hanti hn.1 hn.2 le_rfl]),
      Int.floor_mono (by linarith [hanti le_rfl hn.1 hn.2])⟩
  have hsplit_last : ∑ n ∈ Finset.Icc a b, e (g n) = (∑ n ∈ S, e (g n)) + e (g b) := by
    have hIcc : Finset.Icc a b = insert b S := by
      ext x; simp only [S, Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : b ∉ S := by simp only [S, Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnot, add_comm]
  have hfiber : ∑ n ∈ S, e (g n) =
      ∑ k ∈ Finset.Icc kmin kmax, ∑ n ∈ S.filter (fun n => φ n = k), e (g n) := by
    rw [Finset.sum_fiberwise_of_maps_to hmaps]
  have hfiber_bound : ∀ k ∈ Finset.Icc kmin kmax,
      ‖∑ n ∈ S.filter (fun n => φ n = k), e (g n)‖ ≤ 5 / θ := by
    intro k _
    set Sk := S.filter (fun n => φ n = k)
    set Shi := Sk.filter (fun n => (k : ℝ) + θ ≤ Δ n)
    set Smid := Sk.filter (fun n => (k : ℝ) - θ < Δ n ∧ Δ n < (k : ℝ) + θ)
    set Slo := Sk.filter (fun n => Δ n ≤ (k : ℝ) - θ)
    have hdisj1 : Disjoint Shi Smid := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Shi, Smid, Finset.mem_filter] at h1 h2
      linarith
    have hdisj2 : Disjoint (Shi ∪ Smid) Slo := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_union, Shi, Smid, Slo, Finset.mem_filter] at h1 h2
      rcases h1 with h1 | h1 <;> linarith
    have hunion : Sk = (Shi ∪ Smid) ∪ Slo := by
      ext n
      simp only [Finset.mem_union, Shi, Smid, Slo, Finset.mem_filter]
      constructor
      · intro hn
        by_cases h1 : (k : ℝ) + θ ≤ Δ n
        · exact Or.inl (Or.inl ⟨hn, h1⟩)
        · push Not at h1
          by_cases h2 : Δ n ≤ (k : ℝ) - θ
          · exact Or.inr ⟨hn, h2⟩
          · push Not at h2
            exact Or.inl (Or.inr ⟨hn, h2, h1⟩)
      · rintro ((⟨hn, _⟩ | ⟨hn, _⟩) | ⟨hn, _⟩) <;> exact hn
    have hSk_range : ∀ n ∈ Sk, (k : ℝ) - 1 / 2 ≤ Δ n ∧ Δ n < (k : ℝ) + 1 / 2 := by
      intro n hn
      simp only [Sk, Finset.mem_filter, φ] at hn
      have hfl := Int.floor_eq_iff.mp hn.2
      constructor <;> linarith
    -- Bound on Shi via Kusmin-Landau
    have hShi_le : ‖∑ n ∈ Shi, e (g n)‖ ≤ 1 / θ := by
      by_cases hne : Shi.Nonempty
      · have hconv : ∀ x ∈ Shi, ∀ y ∈ Shi, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ Shi := by
          intro x hx y hy z hxz hzy
          simp only [Shi, Sk, S, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
          have hzS : a ≤ z ∧ z ≤ b - 1 := ⟨by omega, by omega⟩
          have hΔy_le_z : Δ y ≤ Δ z := hanti hzS.1 hzy hy.1.1.2
          have hΔz_le_x : Δ z ≤ Δ x := hanti hx.1.1.1 hxz hzS.2
          have hφz : φ z = k := by
            have hx_fl := Int.floor_eq_iff.mp hx.1.2
            have hy_fl := Int.floor_eq_iff.mp hy.1.2
            exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          exact ⟨⟨hzS, hφz⟩, by linarith⟩
        rw [finset_eq_Icc_of_convex hne hconv]
        refine kusmin_landau g hθ0 hθ_lt.le (k := k) ?_ ?_
        · intro n hn
          rw [← finset_eq_Icc_of_convex hne hconv] at hn
          have hnSk : n ∈ Sk := (Finset.mem_filter.mp hn).1
          have hn_ge : (k : ℝ) + θ ≤ Δ n := (Finset.mem_filter.mp hn).2
          have hn_lt := (hSk_range n hnSk).2
          exact ⟨hn_ge, by linarith⟩
        · intro n hn
          simp only [Finset.mem_Ico] at hn
          have hmin_S : Shi.min' hne ∈ S :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem Shi hne)).1).1
          have hmax_S : Shi.max' hne ∈ S :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem Shi hne)).1).1
          simp only [S, Finset.mem_Icc] at hmin_S hmax_S
          have h1 : a ≤ n := by omega
          have h2 : n + 1 ≤ b - 1 := by omega
          have h3 := hanti h1 (by omega) h2
          dsimp only [Δ] at h3
          rwa [show n + 1 + 1 = n + 2 by omega] at h3
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
        positivity
    -- Bound on Slo via Kusmin-Landau (with integer k - 1)
    have hSlo_le : ‖∑ n ∈ Slo, e (g n)‖ ≤ 1 / θ := by
      by_cases hne : Slo.Nonempty
      · have hconv : ∀ x ∈ Slo, ∀ y ∈ Slo, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ Slo := by
          intro x hx y hy z hxz hzy
          simp only [Slo, Sk, S, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
          have hzS : a ≤ z ∧ z ≤ b - 1 := ⟨by omega, by omega⟩
          have hΔy_le_z : Δ y ≤ Δ z := hanti hzS.1 hzy hy.1.1.2
          have hΔz_le_x : Δ z ≤ Δ x := hanti hx.1.1.1 hxz hzS.2
          have hφz : φ z = k := by
            have hx_fl := Int.floor_eq_iff.mp hx.1.2
            have hy_fl := Int.floor_eq_iff.mp hy.1.2
            exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
          exact ⟨⟨hzS, hφz⟩, by linarith⟩
        rw [finset_eq_Icc_of_convex hne hconv]
        refine kusmin_landau g hθ0 hθ_lt.le (k := k - 1) ?_ ?_
        · intro n hn
          rw [← finset_eq_Icc_of_convex hne hconv] at hn
          have hnSk : n ∈ Sk := (Finset.mem_filter.mp hn).1
          have hn_le : Δ n ≤ (k : ℝ) - θ := (Finset.mem_filter.mp hn).2
          have hn_ge := (hSk_range n hnSk).1
          push_cast
          exact ⟨by linarith, by linarith⟩
        · intro n hn
          simp only [Finset.mem_Ico] at hn
          have hmin_S : Slo.min' hne ∈ S :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.min'_mem Slo hne)).1).1
          have hmax_S : Slo.max' hne ∈ S :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.max'_mem Slo hne)).1).1
          simp only [S, Finset.mem_Icc] at hmin_S hmax_S
          have h1 : a ≤ n := by omega
          have h2 : n + 1 ≤ b - 1 := by omega
          have h3 := hanti h1 (by omega) h2
          dsimp only [Δ] at h3
          rwa [show n + 1 + 1 = n + 2 by omega] at h3
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, norm_zero]
        positivity
    -- Bound on Smid via spacing of Δ
    have hSmid_le : ‖∑ n ∈ Smid, e (g n)‖ ≤ 2 * θ / lam + 1 := by
      calc ‖∑ n ∈ Smid, e (g n)‖
          ≤ ∑ n ∈ Smid, ‖e (g n)‖ := norm_sum_le _ _
        _ = (Smid.card : ℝ) := by simp [norm_e]
        _ ≤ 2 * θ / lam + 1 := by
          by_cases hne : Smid.Nonempty
          · set n1 := Smid.min' hne
            set n2 := Smid.max' hne
            have hn1 : n1 ∈ Smid := Finset.min'_mem Smid hne
            have hn2 : n2 ∈ Smid := Finset.max'_mem Smid hne
            have hn1_le_n2 : n1 ≤ n2 := Finset.min'_le Smid n2 hn2
            have hsub : Smid ⊆ Finset.Icc n1 n2 := by
              intro x hx
              exact Finset.mem_Icc.mpr ⟨Finset.min'_le Smid x hx, Finset.le_max' Smid x hx⟩
            have hcard : (Smid.card : ℝ) ≤ ((n2 - n1 : ℤ) : ℝ) + 1 := by
              have hc : Smid.card ≤ (Finset.Icc n1 n2).card := Finset.card_le_card hsub
              have hicc : ((Finset.Icc n1 n2).card : ℤ) = n2 - n1 + 1 := by
                rw [Int.card_Icc]
                omega
              have hc' : (Smid.card : ℤ) ≤ n2 - n1 + 1 := by
                have : (Smid.card : ℤ) ≤ ((Finset.Icc n1 n2).card : ℤ) := by exact_mod_cast hc
                omega
              exact_mod_cast hc'
            have hn1S : a ≤ n1 := by
              simp only [Smid, Sk, S, Finset.mem_filter, Finset.mem_Icc] at hn1; omega
            have hn2S : n2 ≤ b - 1 := by
              simp only [Smid, Sk, S, Finset.mem_filter, Finset.mem_Icc] at hn2; omega
            have hgap := diff_ge_mul_of_step hstep_Δ hn1S hn1_le_n2 hn2S
            have hΔ1 : Δ n1 < (k : ℝ) + θ := (Finset.mem_filter.mp hn1).2.2
            have hΔ2 : (k : ℝ) - θ < Δ n2 := (Finset.mem_filter.mp hn2).2.1
            have hmul : ((n2 - n1 : ℤ) : ℝ) * lam ≤ 2 * θ := by linarith
            have hdiv : ((n2 - n1 : ℤ) : ℝ) ≤ 2 * θ / lam := (le_div_iff₀ hlam0).mpr hmul
            linarith
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]
            positivity
    -- Combine Shi, Smid, Slo
    have hθ_eq : 2 * θ / lam = 2 / θ := by
      have hsq : θ ^ 2 = lam := Real.sq_sqrt hlam0.le
      rw [← hsq]
      field_simp [hθ0.ne']
    have hone_le : (1 : ℝ) ≤ 1 / θ := by
      rw [le_div_iff₀ hθ0]
      linarith
    calc ‖∑ n ∈ Sk, e (g n)‖
        = ‖(∑ n ∈ Shi, e (g n) + ∑ n ∈ Smid, e (g n)) + ∑ n ∈ Slo, e (g n)‖ := by
          rw [hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
      _ ≤ ‖∑ n ∈ Shi, e (g n)‖ + ‖∑ n ∈ Smid, e (g n)‖ + ‖∑ n ∈ Slo, e (g n)‖ := by
          calc ‖(∑ n ∈ Shi, e (g n) + ∑ n ∈ Smid, e (g n)) + ∑ n ∈ Slo, e (g n)‖
              ≤ ‖∑ n ∈ Shi, e (g n) + ∑ n ∈ Smid, e (g n)‖ + ‖∑ n ∈ Slo, e (g n)‖ :=
                norm_add_le _ _
            _ ≤ ‖∑ n ∈ Shi, e (g n)‖ + ‖∑ n ∈ Smid, e (g n)‖ + ‖∑ n ∈ Slo, e (g n)‖ := by
                gcongr; exact norm_add_le _ _
      _ ≤ 1 / θ + (2 * θ / lam + 1) + 1 / θ := by linarith
      _ = 4 / θ + 1 := by rw [hθ_eq]; ring
      _ ≤ 5 / θ := by
          have hadd : 4 / θ + 1 / θ = 5 / θ := by ring
          linarith
  -- Bound the number of fibers k ∈ [kmin, kmax]
  have hkmin_le : kmin ≤ kmax :=
    Int.floor_mono (by linarith [hanti le_rfl (show a ≤ b - 1 by omega) le_rfl])
  have hcard_k : ((Finset.Icc kmin kmax).card : ℝ) ≤ L + 2 := by
    have hicc : ((Finset.Icc kmin kmax).card : ℤ) = kmax - kmin + 1 := by
      rw [Int.card_Icc]; omega
    have h1 : (kmax : ℝ) ≤ Δ a + 1 / 2 := Int.floor_le _
    have h2 : Δ (b - 1) + 1 / 2 - 1 < (kmin : ℝ) := Int.sub_one_lt_floor _
    have hcast : ((Finset.Icc kmin kmax).card : ℝ) = (kmax : ℝ) - (kmin : ℝ) + 1 := by
      exact_mod_cast hicc
    have hspan_Δ : Δ a - Δ (b - 1) ≤ L := by
      dsimp only [Δ]
      rw [show b - 1 + 1 = b by omega]
      exact hspan
    rw [hcast]
    linarith
  have hone_le : (1 : ℝ) ≤ 1 / θ := by
    rw [le_div_iff₀ hθ0]
    linarith
  calc ‖∑ n ∈ Finset.Icc a b, e (g n)‖
      = ‖(∑ k ∈ Finset.Icc kmin kmax, ∑ n ∈ S.filter (fun n => φ n = k), e (g n)) + e (g b)‖ := by
        rw [hsplit_last, hfiber]
    _ ≤ ‖∑ k ∈ Finset.Icc kmin kmax, ∑ n ∈ S.filter (fun n => φ n = k), e (g n)‖ + ‖e (g b)‖ :=
        norm_add_le _ _
    _ ≤ (∑ k ∈ Finset.Icc kmin kmax, ‖∑ n ∈ S.filter (fun n => φ n = k), e (g n)‖) + 1 := by
        rw [norm_e]; gcongr; exact norm_sum_le _ _
    _ ≤ (∑ _k ∈ Finset.Icc kmin kmax, (5 / θ)) + 1 := by
        gcongr with k hk; exact hfiber_bound k hk
    _ = ((Finset.Icc kmin kmax).card : ℝ) * (5 / θ) + 1 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (L + 2) * (5 / θ) + 1 / θ := by
        have hpos : 0 ≤ 5 / θ := by positivity
        nlinarith
    _ = (5 * L + 11) / Real.sqrt lam := by
        dsimp only [θ]
        ring

end LatticeDisk.Sawtooth
