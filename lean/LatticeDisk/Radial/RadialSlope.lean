import LatticeDisk.Radial.Uniform
import LatticeDisk.Slope.Geometry

/-!
# Linear off-centre surplus and the radial slope (`thm:radial-centres`(b))
-/

namespace LatticeDisk.Radial

open Ferrers Filter Asymptotics

variable {ρ a b : ℝ}

/-- The radial slope `c_rad(a, b) = 1/h_x + 1/h_y - √(1/h_x² + 1/h_y²)`. -/
noncomputable def radialSlope (a b : ℝ) : ℝ :=
  1 / step a + 1 / step b - Real.sqrt (1 / step a ^ 2 + 1 / step b ^ 2)

/-- The three values of `c_rad`. -/
theorem radialSlope_values (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ((a = 0 ∨ a = 1 / 2) ∧ (b = 0 ∨ b = 1 / 2) → radialSlope a b = 2 - Real.sqrt 2) ∧
    (Xor (a = 0 ∨ a = 1 / 2) (b = 0 ∨ b = 1 / 2) → radialSlope a b = 3 - Real.sqrt 5) ∧
    (a ∈ Set.Ioo (0 : ℝ) (1 / 2) ∧ b ∈ Set.Ioo (0 : ℝ) (1 / 2) →
      radialSlope a b = 4 - Real.sqrt 8) := by
  have key : ∀ c ∈ Set.Icc (0 : ℝ) (1 / 2), ¬ (c = 0 ∨ c = 1 / 2) → step c = 1 / 2 := by
    intro c hc h
    by_contra h1
    exact h (eq_or_eq hc fun h2 => h1 (step_half h2))
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · unfold radialSlope; rw [(one_not_half h.1).1, (one_not_half h.2).1]; norm_num
  · unfold radialSlope
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [(one_not_half h1).1, key b hb h2]; norm_num
    · rw [(one_not_half h1).1, key a ha h2]; norm_num
  · unfold radialSlope; rw [step_half h.1, step_half h.2]; norm_num

/-- `u = 1/h`, which lies in `[1, 2]`. -/
lemma inv_step (a : ℝ) : ∃ u, u = 1 / step a ∧ 1 ≤ u ∧ u ≤ 2 ∧ step a * u = 1 := by
  refine ⟨_, rfl, ?_⟩
  rcases step_cases a with h | h <;> rw [h] <;> norm_num

lemma numRows_bounds (hρ : 1 ≤ ρ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ρ * (1 / step a) - 3 / 2 < numRows ρ a b ∧ (numRows ρ a b : ℝ) ≤ ρ * (1 / step a) + 1 := by
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := inv_step a
  rw [← hu]
  have hs := step_pos a
  obtain ⟨N, hN⟩ : ∃ N, N = numRows ρ a b := ⟨_, rfl⟩
  have h0 : 0 < N := hN ▸ (numRows_pos ha hb).2 (by nlinarith [ha.1, ha.2, hb.1, hb.2])
  rw [← hN]
  constructor
  · have h1 := mt lt_numRows.2 (show ¬ N < numRows ρ a b by omega)
    rw [foldedDist_zero hb, not_le] at h1
    have h2 := (foldedDist_bounds ha N).2
    have h3 : ρ - 1 / 4 < foldedDist a N :=
      lt_of_pow_lt_pow_left₀ 2 (foldedDist_nonneg a N) (by nlinarith [hb.1, hb.2])
    have h4 : (ρ - 1 / 4) * u < step a * (N + 1) * u :=
      mul_lt_mul_of_pos_right (h3.trans h2) (by linarith)
    have h5 : step a * (N + 1) * u = N + 1 := by linear_combination ((N : ℝ) + 1) * hu3
    rw [h5] at h4
    linarith
  · have h1 : foldedDist a (N - 1) ≤ ρ :=
      foldedDist_last_le (a := b) (by linarith) (by rw [← numRows_swap]; omega)
    have h2 := (foldedDist_bounds ha (N - 1)).1
    rw [Nat.cast_sub h0, Nat.cast_one] at h2
    have h3 : step a * ((N : ℝ) - 1) * u ≤ ρ * u :=
      mul_le_mul_of_nonneg_right (h2.trans h1) (by linarith)
    have h4 : step a * ((N : ℝ) - 1) * u = N - 1 := by linear_combination ((N : ℝ) - 1) * hu3
    linarith

/-- The largest folded distance at most `t`, for `t ≥ 1/2`. -/
lemma exists_last_le (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) {t : ℝ} (ht : 1 / 2 ≤ t) :
    ∃ i : ℕ, foldedDist a i ≤ t ∧ t < step a * (i + 2) := by
  classical
  have hex : ∃ k : ℕ, t < foldedDist a k := by
    obtain ⟨k, hk⟩ := exists_nat_gt (2 * t + 1)
    exact ⟨k, by linarith [half_le_foldedDist a k]⟩
  have h1 := Nat.find_spec hex
  have h2 : Nat.find hex ≠ 0 := by
    intro h; rw [h, foldedDist_zero ha] at h1; linarith [ha.2]
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero h2
  refine ⟨i, not_lt.1 (Nat.find_min hex (by omega)), ?_⟩
  rw [hi] at h1
  have h3 := (foldedDist_bounds ha (i + 1)).2
  push_cast at h3
  have h4 : t < foldedDist a (i + 1) := h1
  linarith

lemma Pmax_bounds (hρ : 1 ≤ ρ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ρ * Real.sqrt (1 / step a ^ 2 + 1 / step b ^ 2) - 2 < Pmax (shape ρ a b) ∧
    (Pmax (shape ρ a b) : ℝ) ≤ ρ * Real.sqrt (1 / step a ^ 2 + 1 / step b ^ 2) + 2 := by
  obtain ⟨u, hu, hu1, hu2, hu3⟩ := inv_step a
  obtain ⟨v, hv, hv1, hv2, hv3⟩ := inv_step b
  have e : 1 / step a ^ 2 + 1 / step b ^ 2 = u ^ 2 + v ^ 2 := by rw [hu, hv]; ring
  rw [e]
  obtain ⟨S, hS⟩ : ∃ S, S = Real.sqrt (u ^ 2 + v ^ 2) := ⟨_, rfl⟩
  rw [← hS]
  have hS2 : S ^ 2 = u ^ 2 + v ^ 2 := by rw [hS]; exact Real.sq_sqrt (by positivity)
  have hS0 : 0 < S := by rw [hS]; exact Real.sqrt_pos.2 (by positivity)
  have hN : 0 < numRows ρ a b := (numRows_pos ha hb).2 (by nlinarith [ha.1, ha.2, hb.1, hb.2])
  constructor
  · by_cases hc : ρ * S < 4
    · have h1 : (0, 0) ∈ shape ρ a b := by rw [mem_shape]; exact lt_numRows.1 hN
      have h2 : (2 : ℝ) ≤ Pmax (shape ρ a b) := by exact_mod_cast two_add_le_Pmax h1
      linarith
    · push Not at hc
      have half : ∀ w z : ℝ, 1 ≤ w → w ≤ 2 → 1 ≤ z → z ≤ 2 → S ^ 2 = w ^ 2 + z ^ 2 →
          1 / 2 ≤ ρ * w / S := by
        intro w z h1 h2 h3 h4 h5
        rw [le_div_iff₀ hS0]
        have h6 : S * S ≤ 2 * (ρ * w) * S := by
          have h7 : 4 * w ≤ ρ * S * w := mul_le_mul_of_nonneg_right hc (by linarith)
          nlinarith
        have := le_of_mul_le_mul_right h6 hS0
        linarith
      obtain ⟨i, i1, i2⟩ := exists_last_le ha (half u v hu1 hu2 hv1 hv2 hS2)
      obtain ⟨j, j1, j2⟩ := exists_last_le hb (half v u hv1 hv2 hu1 hu2 (by linarith))
      have hmem : (i, j) ∈ shape ρ a b := by
        rw [mem_shape]
        have p1 := pow_le_pow_left₀ (foldedDist_nonneg a i) i1 2
        have p2 := pow_le_pow_left₀ (foldedDist_nonneg b j) j1 2
        have p3 : (ρ * u / S) ^ 2 + (ρ * v / S) ^ 2 = ρ ^ 2 := by
          rw [div_pow, div_pow, ← add_div, hS2, div_eq_iff (by positivity)]; ring
        linarith
      have h6 : (i : ℝ) + j + 2 ≤ Pmax (shape ρ a b) := by exact_mod_cast two_add_le_Pmax hmem
      have k1 := mul_lt_mul_of_pos_right i2 (show 0 < u by linarith)
      have k2 := mul_lt_mul_of_pos_right j2 (show 0 < v by linarith)
      have k3 : step a * ((i : ℝ) + 2) * u = i + 2 := by linear_combination ((i : ℝ) + 2) * hu3
      have k4 : step b * ((j : ℝ) + 2) * v = j + 2 := by linear_combination ((j : ℝ) + 2) * hv3
      have k5 : ρ * u / S * u + ρ * v / S * v = ρ * S := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, div_eq_iff hS0.ne']
        linear_combination -ρ * hS2
      linarith
  · obtain ⟨p, hp1, hp2, hp⟩ := exists_eq_Pmax hN
    have hl : 0 < (shape ρ a b).rowLen (p - 1) := row_pos (by omega)
    have h1 := lt_rowLen.1 (Nat.sub_lt hl one_pos)
    have x1 := (foldedDist_bounds ha (p - 1)).1
    have y1 := (foldedDist_bounds hb ((shape ρ a b).rowLen (p - 1) - 1)).1
    have hP : (Pmax (shape ρ a b) : ℝ) =
        ((p - 1 : ℕ) : ℝ) + (((shape ρ a b).rowLen (p - 1) - 1 : ℕ) : ℝ) + 2 := by
      rw [hp]
      unfold lam
      exact_mod_cast (show p + (shape ρ a b).rowLen (p - 1) =
        p - 1 + ((shape ρ a b).rowLen (p - 1) - 1) + 2 by omega)
    rw [hP]
    obtain ⟨i, hi⟩ : ∃ i : ℝ, i = ((p - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j : ℝ, j = (((shape ρ a b).rowLen (p - 1) - 1 : ℕ) : ℝ) := ⟨_, rfl⟩
    obtain ⟨x, hx⟩ : ∃ x, x = foldedDist a (p - 1) := ⟨_, rfl⟩
    obtain ⟨y, hy⟩ : ∃ y, y = foldedDist b ((shape ρ a b).rowLen (p - 1) - 1) := ⟨_, rfl⟩
    rw [← hi, ← hx] at x1
    rw [← hj, ← hy] at y1
    rw [← hx, ← hy] at h1
    rw [← hi, ← hj]
    have k1 := mul_le_mul_of_nonneg_right x1 (show 0 ≤ u by linarith)
    have k2 := mul_le_mul_of_nonneg_right y1 (show 0 ≤ v by linarith)
    have k3 : step a * i * u = i := by linear_combination i * hu3
    have k4 : step b * j * v = j := by linear_combination j * hv3
    have k5 : x * u + y * v ≤ ρ * S := by
      refine le_of_sq_le_sq ?_ (by positivity)
      have : (ρ * S) ^ 2 = ρ ^ 2 * (u ^ 2 + v ^ 2) := by rw [mul_pow, hS2]
      rw [this]
      nlinarith [sq_nonneg (x * v - y * u), mul_le_mul_of_nonneg_right h1
        (show 0 ≤ u ^ 2 + v ^ 2 by positivity)]
    linarith

/-- **Theorem `thm:radial-centres`(b), first display**: `-4 ≤ B - c_rad ρ ≤ 5`. -/
theorem B_bounds (hρ : 1 ≤ ρ) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    -4 ≤ (B (shape ρ a b) : ℝ) - radialSlope a b * ρ ∧
      (B (shape ρ a b) : ℝ) - radialSlope a b * ρ ≤ 5 := by
  have h1 := numRows_bounds hρ ha hb
  have h2 := numRows_bounds hρ hb ha
  have h3 := Pmax_bounds hρ ha hb
  have h4 : (Pmax (shape ρ a b) : ℝ) + B (shape ρ a b) =
      numRows ρ a b + numRows ρ b a + 1 := by
    have := Pmax_add_B (shape ρ a b)
    rw [numRows_swap ρ a b]
    exact_mod_cast this
  unfold radialSlope
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

/-- **Theorem `thm:radial-centres`(b), second display**: `δ_ρ = (c_rad - c) ρ + O(ρ^{2/3})`,
uniformly over `Ω` and `ρ ≥ 1`. -/
theorem delta_asymptotic : ∃ C : ℝ, ∀ ρ a b : ℝ, 1 ≤ ρ → a ∈ Set.Icc (0 : ℝ) (1 / 2) →
    b ∈ Set.Icc (0 : ℝ) (1 / 2) →
    |(delta (shape ρ a b) : ℝ) - (radialSlope a b - slope a b) * ρ| ≤ C * ρ ^ ((2 : ℝ) / 3) := by
  refine ⟨13221, fun ρ a b hρ ha hb => ?_⟩
  have h1 := Slope.uniform_slope_explicit hρ ha hb ℚ
  rw [eRank_disk_eq_numLengths ℚ ha hb, ENat.toNat_natCast] at h1
  have h2 := B_bounds hρ ha hb
  have h3 : (1 : ℝ) ≤ ρ ^ ((2 : ℝ) / 3) := Real.one_le_rpow hρ (by norm_num)
  have h4 : (delta (shape ρ a b) : ℝ) = B (shape ρ a b) - numLengths (shape ρ a b) := by
    unfold delta; push_cast; rfl
  rw [h4]
  rw [abs_le] at h1 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

lemma slope_edge_lt {b : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (h : b ≠ 1 / 4) :
    slope b 0 < 3 - Real.sqrt 5 := by
  have h1 := Slope.slope_strictConcaveOn_edge_bottom.2 hb
    (show 1 / 2 - b ∈ Set.Icc (0 : ℝ) (1 / 2) by constructor <;> linarith [hb.1, hb.2])
    (fun hc => h (by linarith)) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul, slope_symm_fst] at h1
  rw [show 1 / 2 * b + 1 / 2 * (1 / 2 - b) = 1 / 4 by ring, Slope.slope_quarter_zero] at h1
  linarith

lemma slope_edge {a b : ℝ} (ha : a = 0 ∨ a = 1 / 2) : slope a b = slope b 0 := by
  rcases ha with rfl | rfl
  · exact (slope_swap 0 b).symm
  · rw [← slope_symm_fst, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, slope_swap]

/-- **Theorem `thm:radial-centres`(b)**: `c ≤ c_rad` on `Ω`, with equality exactly at the nine
uniform-gap centres. -/
theorem slope_lt_radialSlope_iff (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    slope a b ≤ radialSlope a b ∧
      (slope a b < radialSlope a b ↔ ¬ (a ∈ uniformCoord ∧ b ∈ uniformCoord)) := by
  obtain ⟨v1, v2, v3⟩ := radialSlope_values ha hb
  suffices h : (a ∈ uniformCoord ∧ b ∈ uniformCoord → slope a b = radialSlope a b) ∧
      (¬ (a ∈ uniformCoord ∧ b ∈ uniformCoord) → slope a b < radialSlope a b) by
    by_cases hc : a ∈ uniformCoord ∧ b ∈ uniformCoord
    · exact ⟨(h.1 hc).le, by simp [hc, (h.1 hc).not_lt]⟩
    · exact ⟨(h.2 hc).le, by simp [hc, h.2 hc]⟩
  have hmem : ∀ {c : ℝ}, c ∈ uniformCoord ↔ (c = 0 ∨ c = 1 / 2) ∨ c = 1 / 4 := by
    intro c; simp only [uniformCoord, Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
  have hint : ∀ {c : ℝ}, c ∈ Set.Icc (0 : ℝ) (1 / 2) → ¬ (c = 0 ∨ c = 1 / 2) →
      c ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
    intro c hc h
    by_contra h1
    exact h (eq_or_eq hc h1)
  have hq : ¬ ((1 / 4 : ℝ) = 0 ∨ (1 / 4 : ℝ) = 1 / 2) := by norm_num
  by_cases h1 : a = 0 ∨ a = 1 / 2 <;> by_cases h2 : b = 0 ∨ b = 1 / 2
  · rw [v1 ⟨h1, h2⟩]
    refine ⟨fun _ => slope_of_mem_omegaCorners ⟨by simpa using h1, by simpa using h2⟩, fun h => ?_⟩
    exact absurd ⟨hmem.2 (Or.inl h1), hmem.2 (Or.inl h2)⟩ h
  · rw [v2 (Or.inl ⟨h1, h2⟩), slope_edge h1]
    refine ⟨fun h => ?_, fun h => slope_edge_lt hb fun hc => h ⟨hmem.2 (Or.inl h1), hmem.2 (Or.inr hc)⟩⟩
    rw [(hmem.1 h.2).resolve_left h2, Slope.slope_quarter_zero]
  · rw [v2 (Or.inr ⟨h2, h1⟩), ← slope_swap, slope_edge h2]
    refine ⟨fun h => ?_, fun h => slope_edge_lt ha fun hc => h ⟨hmem.2 (Or.inr hc), hmem.2 (Or.inl h2)⟩⟩
    rw [(hmem.1 h.1).resolve_left h1, Slope.slope_quarter_zero]
  · rw [v3 ⟨hint ha h1, hint hb h2⟩]
    have hO : (a, b) ∈ Omega := ⟨ha, hb⟩
    refine ⟨fun h => ?_, fun h => lt_of_le_of_ne (Slope.slope_le_max hO) fun hc => ?_⟩
    · rw [(hmem.1 h.1).resolve_left h1, (hmem.1 h.2).resolve_left h2, slope_quarter]
    · have := (Slope.slope_eq_max_iff hO).1 hc
      simp only [Prod.mk.injEq] at this
      exact h ⟨hmem.2 (Or.inr this.1), hmem.2 (Or.inr this.2)⟩

/-- **Theorem `thm:radial-centres`(b)**: the nine centres are exactly those in `Ω` where the surplus
vanishes at every nonempty radius, and exactly those where it is `o(ρ)`. -/
theorem uniform_centres_tfae (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    [a ∈ uniformCoord ∧ b ∈ uniformCoord,
      ∀ ρ, Real.sqrt (a ^ 2 + b ^ 2) ≤ ρ → delta (shape ρ a b) = 0,
      (fun ρ : ℝ => (delta (shape ρ a b) : ℝ)) =o[atTop] fun ρ : ℝ => ρ].TFAE := by
  tfae_have 1 → 2 := fun h ρ hρ => delta_uniform h.1 h.2 (numRows_pos_of_sqrt ha hb hρ)
  tfae_have 2 → 3 := by
    intro h
    refine IsLittleO.congr' (f₁ := fun _ => (0 : ℝ)) (isLittleO_zero _ _) ?_ EventuallyEq.rfl
    filter_upwards [eventually_ge_atTop (Real.sqrt (a ^ 2 + b ^ 2))] with ρ hρ
    rw [h ρ hρ]; simp
  tfae_have 3 → 1 := by
    intro h
    by_contra hc
    have hlt := (slope_lt_radialSlope_iff ha hb).2.2 hc
    obtain ⟨C, hC⟩ := delta_asymptotic
    have h1 : Tendsto (fun ρ : ℝ => C * ρ ^ (-(1 / 3 : ℝ))) atTop (nhds (C * 0)) :=
      (tendsto_rpow_neg_atTop (by norm_num)).const_mul C
    rw [mul_zero] at h1
    have hε : 0 < (radialSlope a b - slope a b) / 2 := by linarith
    have h2 := h.bound hε
    have h3 := h1.eventually_lt_const hε
    obtain ⟨ρ, h2, h3, hρ⟩ := (h2.and (h3.and (eventually_ge_atTop (1 : ℝ)))).exists
    have h4 := hC ρ a b hρ ha hb
    have hρ0 : 0 < ρ := by linarith
    have h5 : ρ ^ ((2 : ℝ) / 3) = ρ ^ (-(1 / 3 : ℝ)) * ρ := by
      nth_rewrite 3 [← Real.rpow_one ρ]
      rw [← Real.rpow_add hρ0]; norm_num
    rw [h5, ← mul_assoc] at h4
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hρ0] at h2
    have h6 := mul_lt_mul_of_pos_right h3 hρ0
    have h7 := (abs_le.1 h2).2
    have h8 := (abs_le.1 h4).1
    linarith
  tfae_finish

/-- **Theorem `thm:radial-centres`(b), last sentence**: for fixed `m ≥ 1` the generic radial rank
over `ℝ` is `c_rad(a, b) ρ + O_m(1)`, uniformly over `Ω` and `ρ ≥ 1`. -/
theorem generic_rank_slope {m : ℕ} (hm : 1 ≤ m) : ∃ C : ℝ, ∀ ρ a b : ℝ, 1 ≤ ρ →
    a ∈ Set.Icc (0 : ℝ) (1 / 2) → b ∈ Set.Icc (0 : ℝ) (1 / 2) →
    ∃ n : ℕ, IsGenericRank ℝ m ρ a b n ∧ |(n : ℝ) - radialSlope a b * ρ| ≤ C := by
  refine ⟨m + 6, fun ρ a b hρ ha hb => ⟨_, isGenericRank_kappa ℝ ha hb m ρ, ?_⟩⟩
  have hsq : Real.sqrt (a ^ 2 + b ^ 2) ≤ ρ :=
    (Real.sqrt_le_left (by linarith)).2 (by nlinarith [ha.1, ha.2, hb.1, hb.2])
  obtain ⟨-, h1, h2⟩ := disk_reduction_real ha hb hsq (d := m + 1) (by omega)
  have h3 := B_bounds hρ ha hb
  have n1 := (numRows_bounds hρ ha hb).1
  have n2 := (numRows_bounds hρ hb ha).1
  rw [numRows_swap] at n2
  have k1 : (kappa (m + 1) (shape ρ a b) : ℝ) ≤ B (shape ρ a b) + m := by
    exact_mod_cast (show kappa (m + 1) (shape ρ a b) ≤ B (shape ρ a b) + m by omega)
  have hsl : radialSlope a b ≤ 1 / step a ∧ radialSlope a b ≤ 1 / step b := by
    have s1 : 1 / step a ≤ Real.sqrt (1 / step a ^ 2 + 1 / step b ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := step_pos b
      rw [div_pow, one_pow]
      linarith [show 0 ≤ 1 / step b ^ 2 by positivity]
    have s2 : 1 / step b ≤ Real.sqrt (1 / step a ^ 2 + 1 / step b ^ 2) := by
      refine Real.le_sqrt_of_sq_le ?_
      have := step_pos a
      rw [div_pow, one_pow]
      linarith [show 0 ≤ 1 / step a ^ 2 by positivity]
    unfold radialSlope
    constructor <;> linarith
  have m1 := mul_le_mul_of_nonneg_right hsl.1 (show 0 ≤ ρ by linarith)
  have m2 := mul_le_mul_of_nonneg_right hsl.2 (show 0 ≤ ρ by linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have k2 : (numRows ρ a b : ℝ) ≤ kappa (m + 1) (shape ρ a b) + 2 ∨
      (numCols ρ a b : ℝ) ≤ kappa (m + 1) (shape ρ a b) + 2 ∨
      (B (shape ρ a b) : ℝ) + m ≤ kappa (m + 1) (shape ρ a b) + 2 := by
    exact_mod_cast (show numRows ρ a b ≤ kappa (m + 1) (shape ρ a b) + 2 ∨
      numCols ρ a b ≤ kappa (m + 1) (shape ρ a b) + 2 ∨
      B (shape ρ a b) + m ≤ kappa (m + 1) (shape ρ a b) + 2 by omega)
  rw [abs_le]
  constructor
  · rcases k2 with k2 | k2 | k2 <;> linarith [h3.1]
  · linarith [h3.2]

end LatticeDisk.Radial
