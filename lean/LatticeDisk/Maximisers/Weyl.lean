import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.NumberTheory.Real.Irrational

/-!
# Weyl equidistribution for irrational multiples

Proves Weyl's equidistribution theorem for `n ↦ Int.fract (n * α)` for any irrational `α : ℝ`:
- `weyl_tendsto_continuousMap`: Cesàro convergence on `C(AddCircle 1, ℂ)` via density of
  trigonometric polynomials (`span_fourier_closure_eq_top`).
- `weyl_tendsto_continuousOn_Icc`: for every `f : ℝ → ℝ` continuous on `[0, 1]`,
  `(1 / N) ∑_{n=1}^N f(Int.fract (n * α)) → ∫ t in 0..1, f t`.
- `weyl_density_Icc`, `weyl_density_Ioo`, `weyl_density_Ico`, `weyl_density_Ioc`:
  for every `0 ≤ a ≤ b ≤ 1`, the set `{n ≥ 1 | Int.fract (n * α) ∈ I}` has natural density `b - a`.

This serves both `cor:max-scaling`(d) (`α = √8`) and `thm:radial-nongeneric`(a)(i) (`α = 1 / √2`).
-/

namespace LatticeDisk.Maximisers.Weyl

open Filter Topology MeasureTheory

local instance : Fact ((0 : ℝ) < 1) := ⟨by norm_num⟩

/-! ### Step 1: Exponential sums for `fourier k` on `AddCircle (1 : ℝ)` -/

private lemma fourier_apply_nat_mul (k : ℤ) (α : ℝ) (n : ℕ) :
    @fourier 1 k (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
      (@fourier 1 k (α : AddCircle (1 : ℝ))) ^ n := by
  rw [fourier_coe_apply, fourier_coe_apply, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma fourier_ne_one_of_irrational {α : ℝ} (hα : Irrational α) {k : ℤ} (hk : k ≠ 0) :
    @fourier 1 k (α : AddCircle (1 : ℝ)) ≠ 1 := by
  intro heq
  rw [fourier_apply] at heq
  have h1 : (@AddCircle.toCircle 1 (k • (α : AddCircle (1 : ℝ))) : ℂ) =
      (@AddCircle.toCircle 1 (0 : AddCircle (1 : ℝ)) : ℂ) := by
    simpa [map_zero] using heq
  have h2 : k • (α : AddCircle (1 : ℝ)) = 0 :=
    AddCircle.injective_toCircle (by norm_num : (1 : ℝ) ≠ 0) (Subtype.ext h1)
  have hcast : k • (α : AddCircle (1 : ℝ)) = (((k : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
  rw [hcast, QuotientAddGroup.eq_zero_iff] at h2
  rcases h2 with ⟨m, hm⟩
  dsimp only at hm
  rw [zsmul_eq_mul, mul_one] at hm
  have hk_real : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
  have hrat : α = ((m : ℚ) / (k : ℚ) : ℚ) := by
    push_cast
    rw [eq_div_iff hk_real]
    linarith
  exact hα ⟨(m : ℚ) / (k : ℚ), hrat.symm⟩

private lemma tendsto_cesaro_fourier {α : ℝ} (hα : Irrational α) (k : ℤ) :
    Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        @fourier 1 k (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))
      atTop (nhds (∫ x : AddCircle (1 : ℝ), @fourier 1 k x ∂AddCircle.haarAddCircle)) := by
  by_cases hk : k = 0
  · subst hk
    have hint : ∫ x : AddCircle (1 : ℝ), @fourier 1 0 x ∂AddCircle.haarAddCircle = 1 := by
      simp
    rw [hint]
    refine tendsto_atTop_of_eventually_const (i₀ := 1) fun N hN => ?_
    simp only [fourier_zero, Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul,
      mul_one]
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    exact inv_mul_cancel₀ hN0
  · have hint : ∫ x : AddCircle (1 : ℝ), @fourier 1 k x ∂AddCircle.haarAddCircle = 0 := by
      have h := orthonormal_fourier (T := (1 : ℝ))
      have h0 := (orthonormal_iff_ite.1 h) 0 k
      rw [if_neg (Ne.symm hk)] at h0
      rw [ContinuousMap.inner_toLp AddCircle.haarAddCircle (fourier 0) (fourier k)] at h0
      simpa [fourier_zero] using h0
    rw [hint]
    set z : ℂ := @fourier 1 k (α : AddCircle (1 : ℝ))
    have hz_ne : z ≠ 1 := fourier_ne_one_of_irrational hα hk
    have hz_norm : ‖z‖ = 1 := Circle.norm_coe _
    have hbd : ∀ N : ℕ, 1 ≤ N →
        ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
            @fourier 1 k (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖ ≤
          2 / (‖z - 1‖ * (N : ℝ)) := by
      intro N hN
      have hsum : ∑ n ∈ Finset.Icc 1 N, @fourier 1 k (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) =
          z * ∑ j ∈ Finset.range N, z ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun n _ => n - 1) ?_ ?_ ?_ ?_
        · intro n hn; rw [Finset.mem_Icc] at hn; exact Finset.mem_range.2 (by omega)
        · intro n₁ hn₁ n₂ hn₂ heq; rw [Finset.mem_Icc] at hn₁ hn₂; omega
        · intro j hj; rw [Finset.mem_range] at hj
          exact ⟨j + 1, Finset.mem_Icc.2 ⟨by omega, by omega⟩, by omega⟩
        · intro n hn
          rw [Finset.mem_Icc] at hn
          rw [fourier_apply_nat_mul]
          have h1 : n = (n - 1) + 1 := by omega
          conv_lhs => rw [h1, pow_succ']
      rw [hsum, geom_sum_eq hz_ne, norm_mul, norm_inv, Complex.norm_natCast, norm_mul,
        hz_norm, one_mul, norm_div]
      have hnum : ‖z ^ N - 1‖ ≤ 2 := by
        calc ‖z ^ N - 1‖ ≤ ‖z ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = 2 := by rw [norm_pow, hz_norm, one_pow, norm_one]; norm_num
      have hden_pos : 0 < ‖z - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hz_ne)
      have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
      calc (N : ℝ)⁻¹ * (‖z ^ N - 1‖ / ‖z - 1‖)
          ≤ (N : ℝ)⁻¹ * (2 / ‖z - 1‖) := by gcongr
        _ = 2 / (‖z - 1‖ * (N : ℝ)) := by ring
    have htend : Tendsto (fun N : ℕ => 2 / (‖z - 1‖ * (N : ℝ))) atTop (nhds 0) := by
      have h1 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
      have h2 := h1.const_mul (2 / ‖z - 1‖)
      simp only [mul_zero] at h2
      refine h2.congr fun N => ?_; ring
    refine squeeze_zero_norm' ?_ htend
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact hbd N hN

/-! ### Step 2: Density of trigonometric polynomials in `C(AddCircle 1, ℂ)` -/

/-- Weyl equidistribution for every continuous function on `AddCircle (1 : ℝ)`. -/
theorem weyl_tendsto_continuousMap {α : ℝ} (hα : Irrational α) (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto
      (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
        f (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))
      atTop (nhds (∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle)) := by
  -- First prove for every trigonometric polynomial in `span ℂ (range fourier)`
  have hspan : ∀ P ∈ Submodule.span ℂ (Set.range (@fourier 1)),
      Tendsto
        (fun N : ℕ => ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N,
          P (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))
        atTop (nhds (∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle)) := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · rintro _ ⟨k, rfl⟩
      exact tendsto_cesaro_fourier hα k
    · simp only [ContinuousMap.coe_zero, Pi.zero_apply, Finset.sum_const_zero, mul_zero,
        integral_zero]
      exact tendsto_const_nhds
    · intro g₁ g₂ _ _ hg₁ hg₂
      have hint1 : Integrable (fun x : AddCircle (1 : ℝ) => g₁ x) AddCircle.haarAddCircle :=
        g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hint2 : Integrable (fun x : AddCircle (1 : ℝ) => g₂ x) AddCircle.haarAddCircle :=
        g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have hsum := hg₁.add hg₂
      rw [← integral_add hint1 hint2] at hsum
      refine hsum.congr fun N => ?_
      simp only [ContinuousMap.coe_add, Pi.add_apply, Finset.sum_add_distrib, mul_add]
    · intro c g _ hg
      have hsmul := hg.const_mul c
      rw [← integral_const_mul] at hsmul
      refine hsmul.congr fun N => ?_
      simp only [ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      ring
  -- Extend to arbitrary `f ∈ C(AddCircle 1, ℂ)` by uniform approximation
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hmem : f ∈ (Submodule.span ℂ (Set.range (@fourier 1))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]; trivial
  rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, Metric.mem_closure_iff] at hmem
  obtain ⟨P, hP, hdist⟩ := hmem (ε / 3) (by linarith)
  rw [dist_eq_norm] at hdist
  have hP_tend := Metric.tendsto_atTop.1 (hspan P hP) (ε / 3) (by linarith)
  obtain ⟨N₀, hN₀⟩ := hP_tend
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hP_close : ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, P (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
      ∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle‖ < ε / 3 := by
    simpa [dist_eq_norm] using hN₀ N hN0
  have hdiff_sum : ‖((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
      ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, P (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))‖ ≤
      ‖f - P‖ := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
    have h1 : ‖∑ n ∈ Finset.Icc 1 N, (f (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
        P (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))‖ ≤
        ∑ _n ∈ Finset.Icc 1 N, ‖f - P‖ := by
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun n _ => ?_)
      exact ContinuousMap.norm_coe_le_norm (f - P) _
    simp only [Finset.sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul] at h1
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    calc (N : ℝ)⁻¹ * ‖∑ n ∈ Finset.Icc 1 N, (f (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)) -
            P (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ)))‖
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * ‖f - P‖) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hN_pos.le)
      _ = ‖f - P‖ := by field_simp [hN_pos.ne']
  have hdiff_int : ‖∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle -
      ∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle‖ ≤ ‖f - P‖ := by
    have hint1 : Integrable (fun x : AddCircle (1 : ℝ) => f x) AddCircle.haarAddCircle :=
      f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x : AddCircle (1 : ℝ) => P x) AddCircle.haarAddCircle :=
      P.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hint1 hint2]
    calc ‖∫ x : AddCircle (1 : ℝ), (f x - P x) ∂AddCircle.haarAddCircle‖
        ≤ ∫ x : AddCircle (1 : ℝ), ‖f x - P x‖ ∂AddCircle.haarAddCircle := norm_integral_le_integral_norm _
      _ ≤ ∫ _x : AddCircle (1 : ℝ), ‖f - P‖ ∂AddCircle.haarAddCircle := by
          refine integral_mono (hint1.sub hint2).norm (integrable_const _) fun x => ?_
          exact ContinuousMap.norm_coe_le_norm (f - P) x
      _ = ‖f - P‖ := by simp [Measure.real]
  rw [dist_eq_norm]
  set A := ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, f (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))
  set B := ((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, P (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))
  set If := ∫ x : AddCircle (1 : ℝ), f x ∂AddCircle.haarAddCircle
  set IP := ∫ x : AddCircle (1 : ℝ), P x ∂AddCircle.haarAddCircle
  have htri : ‖A - If‖ ≤ ‖A - B‖ + ‖B - IP‖ + ‖If - IP‖ := by
    calc ‖A - If‖ = ‖(A - B) + (B - IP) - (If - IP)‖ := by congr 1; ring
      _ ≤ ‖(A - B) + (B - IP)‖ + ‖If - IP‖ := norm_sub_le _ _
      _ ≤ ‖A - B‖ + ‖B - IP‖ + ‖If - IP‖ := by gcongr; exact norm_add_le _ _
  linarith

/-! ### Step 3: Real-valued continuous periodic functions and continuous functions on `[0, 1]` -/

/-- Lift a continuous function `g : ℝ → ℝ` with `g 0 = g 1` to `C(AddCircle 1, ℂ)` agreeing with
`g` on `[0, 1)`. -/
private noncomputable def periodicLift (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (h01 : g 0 = g 1) : C(AddCircle (1 : ℝ), ℂ) := by
  let gper : ℝ → ℝ := fun x => g (Int.fract x)
  have hper : Function.Periodic gper 1 := fun x => by
    dsimp only [gper]; rw [Int.fract_add_one]
  have hcont_gper : Continuous gper := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x = ⌊x⌋
    · -- At integers, glue left limit (`→ 1⁻`, value `g 1 = g 0`) and right limit (`→ 0⁺`, value `g 0`)
      have hgx : gper x = g 0 := by
        dsimp only [gper]; rw [Int.fract, ← hx, sub_self]
      rw [ContinuousAt, hgx]
      have hsup : nhds x = nhdsWithin x (Set.Iio x) ⊔ nhdsWithin x (Set.Ici x) := by
        rw [← nhdsWithin_union, Set.Iio_union_Ici, nhdsWithin_univ]
      rw [hsup, tendsto_sup]
      constructor
      · -- Left limit: `y ∈ (x - 1, x)` has `Int.fract y = y - (x - 1) → 1⁻`
        have hfl : ∀ᶠ y in nhdsWithin x (Set.Iio x), Int.fract y = y - x + 1 := by
          filter_upwards [Ioo_mem_nhdsLT (show x - 1 < x by linarith)] with y hy
          have hfloor : ⌊y⌋ = ⌊x⌋ - 1 := by
            rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith [hy.1, hy.2]
          rw [Int.fract, hfloor]; push_cast; linarith
        have h1 : Tendsto (fun y : ℝ => y - x + 1) (nhdsWithin x (Set.Iio x))
            (nhdsWithin 1 (Set.Icc 0 1)) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have : Tendsto (fun y : ℝ => y - x + 1) (nhds x) (nhds (x - x + 1)) :=
              ((continuous_id.sub continuous_const).add continuous_const).continuousAt.tendsto
            simpa using this.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ioo_mem_nhdsLT (show x - 1 < x by linarith)] with y hy
            exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h2 : Tendsto g (nhdsWithin 1 (Set.Icc 0 1)) (nhds (g 0)) := by
          rw [h01]; exact hg 1 ⟨by norm_num, le_rfl⟩
        exact (h2.comp h1).congr' (by filter_upwards [hfl] with y hy; simp [gper, hy])
      · -- Right limit: `y ∈ [x, x + 1)` has `Int.fract y = y - x → 0⁺`
        have hfl : ∀ᶠ y in nhdsWithin x (Set.Ici x), Int.fract y = y - x := by
          filter_upwards [Ico_mem_nhdsGE (show x < x + 1 by linarith)] with y hy
          have hfloor : ⌊y⌋ = ⌊x⌋ := by
            rw [Int.floor_eq_iff]; constructor <;> linarith [hy.1, hy.2]
          rw [Int.fract, hfloor]; linarith
        have h1 : Tendsto (fun y : ℝ => y - x) (nhdsWithin x (Set.Ici x))
            (nhdsWithin 0 (Set.Icc 0 1)) := by
          rw [tendsto_nhdsWithin_iff]
          constructor
          · have : Tendsto (fun y : ℝ => y - x) (nhds x) (nhds (x - x)) :=
              (continuous_id.sub continuous_const).continuousAt.tendsto
            simpa using this.mono_left nhdsWithin_le_nhds
          · filter_upwards [Ico_mem_nhdsGE (show x < x + 1 by linarith)] with y hy
            exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
        have h2 : Tendsto g (nhdsWithin 0 (Set.Icc 0 1)) (nhds (g 0)) :=
          hg 0 ⟨le_rfl, by norm_num⟩
        exact (h2.comp h1).congr' (by filter_upwards [hfl] with y hy; simp [gper, hy])
    · -- Away from integers, `Int.fract` is continuous at `x` and lies in `(0, 1)`
      have hgt : (⌊x⌋ : ℝ) < x := lt_of_le_of_ne (Int.floor_le x) (Ne.symm hx)
      have hlt : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      have hfl : ∀ᶠ y in nhds x, Int.fract y = y - (⌊x⌋ : ℝ) := by
        filter_upwards [Ioo_mem_nhds hgt hlt] with y hy
        have hfloor : ⌊y⌋ = ⌊x⌋ := by
          rw [Int.floor_eq_iff]; exact ⟨hy.1.le, hy.2⟩
        rw [Int.fract, hfloor]
      have h1 : Tendsto (fun y : ℝ => y - (⌊x⌋ : ℝ)) (nhds x) (nhdsWithin (Int.fract x) (Set.Icc 0 1)) := by
        rw [tendsto_nhdsWithin_iff]
        constructor
        · exact (continuous_id.sub continuous_const).continuousAt.tendsto
        · filter_upwards [Ioo_mem_nhds hgt hlt] with y hy
          exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
      have h2 : Tendsto g (nhdsWithin (Int.fract x) (Set.Icc 0 1)) (nhds (g (Int.fract x))) :=
        hg (Int.fract x) ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩
      exact (h2.comp h1).congr' (by filter_upwards [hfl] with y hy; simp [gper, hy])
  have hcont_lift : Continuous hper.lift := by
    rw [continuous_coinduced_dom]
    exact hcont_gper
  exact ⟨fun z => (hper.lift z : ℂ), Complex.continuous_ofReal.comp hcont_lift⟩

private lemma periodicLift_apply (g : ℝ → ℝ) (hg : ContinuousOn g (Set.Icc 0 1))
    (h01 : g 0 = g 1) (x : ℝ) :
    periodicLift g hg h01 (x : AddCircle (1 : ℝ)) = (g (Int.fract x) : ℂ) := rfl

/-- Weyl equidistribution for continuous functions on `[0, 1]` with `g 0 = g 1`. -/
lemma weyl_tendsto_periodic_Icc {α : ℝ} (hα : Irrational α) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc 0 1)) (h01 : g 0 = g 1) :
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, g (Int.fract ((n : ℝ) * α)))
      atTop (nhds (∫ t in (0 : ℝ)..1, g t)) := by
  let F := periodicLift g hg h01
  have hC := weyl_tendsto_continuousMap hα F
  have hRe := (Complex.continuous_re.tendsto _).comp hC
  have hLHS : ∀ N : ℕ,
      (((N : ℂ)⁻¹) * ∑ n ∈ Finset.Icc 1 N, F (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))).re =
      (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, g (Int.fract ((n : ℝ) * α)) := by
    intro N
    have hsum_re : (∑ n ∈ Finset.Icc 1 N, F (((n : ℝ) * α : ℝ) : AddCircle (1 : ℝ))) =
        ((∑ n ∈ Finset.Icc 1 N, g (Int.fract ((n : ℝ) * α)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      exact periodicLift_apply g hg h01 _
    rw [hsum_re, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
      Complex.ofReal_re, one_div]
  have hRHS : (∫ x : AddCircle (1 : ℝ), F x ∂AddCircle.haarAddCircle).re = ∫ t in (0 : ℝ)..1, g t := by
    rw [AddCircle.integral_haarAddCircle, inv_one, one_smul]
    have hpre : ∫ x : AddCircle (1 : ℝ), F x = ∫ t in (0 : ℝ)..1, F (t : AddCircle (1 : ℝ)) := by
      rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
      simpa using (AddCircle.integral_preimage (T := (1 : ℝ)) (0 : ℝ) (fun z : AddCircle (1 : ℝ) => F z)).symm
    rw [hpre]
    have heq : ∫ t in (0 : ℝ)..1, F (t : AddCircle (1 : ℝ)) =
        ((∫ t in (0 : ℝ)..1, g t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
      rw [periodicLift_apply]
      by_cases ht1 : t = 1
      · subst ht1
        rw [Int.fract_one, h01]
      · have hlt : t < 1 := lt_of_le_of_ne ht.2 ht1
        rw [Int.fract_eq_self.2 ⟨ht.1, hlt⟩]
    rw [heq, Complex.ofReal_re]
  rw [hRHS] at hRe
  exact hRe.congr fun N => hLHS N

/-- Trapezoid bump function supported in `(a, b)`, equal to `1` on `[a + δ, b - δ]`. -/
private noncomputable def trap (a b δ t : ℝ) : ℝ :=
  max 0 (min 1 (min ((t - a) / δ) ((b - t) / δ)))

private lemma continuous_trap (a b δ : ℝ) : Continuous (trap a b δ) := by
  unfold trap; fun_prop

private lemma trap_nonneg (a b δ t : ℝ) : 0 ≤ trap a b δ t := le_max_left _ _

private lemma trap_le_one (a b δ t : ℝ) : trap a b δ t ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma trap_eq_zero_of_le_left {a b δ t : ℝ} (hδ : 0 < δ) (ht : t ≤ a) :
    trap a b δ t = 0 := by
  unfold trap
  refine max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_left _ _) ?_))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma trap_eq_zero_of_ge_right {a b δ t : ℝ} (hδ : 0 < δ) (ht : b ≤ t) :
    trap a b δ t = 0 := by
  unfold trap
  refine max_eq_left (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_))
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le

private lemma trap_eq_one_of_mem {a b δ t : ℝ} (hδ : 0 < δ) (ht1 : a + δ ≤ t) (ht2 : t ≤ b - δ) :
    trap a b δ t = 1 := by
  unfold trap
  have h1 : 1 ≤ (t - a) / δ := (one_le_div hδ).2 (by linarith)
  have h2 : 1 ≤ (b - t) / δ := (one_le_div hδ).2 (by linarith)
  rw [min_eq_left (le_min h1 h2), max_eq_right (by norm_num)]

private lemma integral_trap_ge {a b δ : ℝ} (ha : 0 ≤ a) (_hab : a ≤ b) (hb : b ≤ 1) (hδ : 0 < δ) :
    b - a - 2 * δ ≤ ∫ t in (0 : ℝ)..1, trap a b δ t := by
  by_cases hshort : b - a ≤ 2 * δ
  · have hnn : 0 ≤ ∫ t in (0 : ℝ)..1, trap a b δ t :=
      intervalIntegral.integral_nonneg (by norm_num) fun t _ => trap_nonneg a b δ t
    linarith
  · push Not at hshort
    have hcont : Continuous (trap a b δ) := continuous_trap a b δ
    have h1 : ∫ t in (0 : ℝ)..1, trap a b δ t =
        (∫ t in (0 : ℝ)..(a + δ), trap a b δ t) +
        (∫ t in (a + δ)..(b - δ), trap a b δ t) +
        (∫ t in (b - δ)..1, trap a b δ t) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          hcont.continuousOn.intervalIntegrable hcont.continuousOn.intervalIntegrable,
        intervalIntegral.integral_add_adjacent_intervals
          hcont.continuousOn.intervalIntegrable hcont.continuousOn.intervalIntegrable]
    have hnn1 : 0 ≤ ∫ t in (0 : ℝ)..(a + δ), trap a b δ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => trap_nonneg a b δ t
    have hnn3 : 0 ≤ ∫ t in (b - δ)..1, trap a b δ t :=
      intervalIntegral.integral_nonneg (by linarith) fun t _ => trap_nonneg a b δ t
    have hmid : ∫ t in (a + δ)..(b - δ), trap a b δ t = b - a - 2 * δ := by
      have hcongr : ∫ t in (a + δ)..(b - δ), trap a b δ t = ∫ _t in (a + δ)..(b - δ), (1 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le (by linarith)] at ht
        exact trap_eq_one_of_mem hδ ht.1 ht.2
      rw [hcongr]
      simp; ring
    linarith

/-- Weyl equidistribution for ANY function `f : ℝ → ℝ` continuous on `[0, 1]`
(no periodicity `f 0 = f 1` required). -/
theorem weyl_tendsto_continuousOn_Icc {α : ℝ} (hα : Irrational α) {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc 0 1)) :
    Tendsto
      (fun N : ℕ => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N, f (Int.fract ((n : ℝ) * α)))
      atTop (nhds (∫ t in (0 : ℝ)..1, f t)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc.image_of_continuousOn hf.norm).bddAbove
  set M : ℝ := max M₀ 0 + 1
  have hM_pos : 0 < M := by positivity
  have hf_bd : ∀ t ∈ Set.Icc (0 : ℝ) 1, -M ≤ f t ∧ f t ≤ M := by
    intro t ht
    have h1 : |f t| ≤ M₀ := by
      have := hM₀ ⟨t, ht, rfl⟩
      simpa [Real.norm_eq_abs] using this
    have h2 : |f t| ≤ M := by linarith [le_max_left M₀ 0]
    exact abs_le.1 h2
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := min (1 / 4) (ε / (12 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ_le : δ ≤ ε / (12 * M) := min_le_right _ _
  let χ : ℝ → ℝ := trap 0 1 δ
  let glo : ℝ → ℝ := fun t => χ t * f t + (1 - χ t) * (-M)
  let ghi : ℝ → ℝ := fun t => χ t * f t + (1 - χ t) * M
  have hχ0 : χ 0 = 0 := trap_eq_zero_of_le_left hδ_pos le_rfl
  have hχ1 : χ 1 = 0 := trap_eq_zero_of_ge_right hδ_pos le_rfl
  have hglo_cont : ContinuousOn glo (Set.Icc 0 1) :=
    ((continuous_trap 0 1 δ).continuousOn.mul hf).add
      ((continuousOn_const.sub (continuous_trap 0 1 δ).continuousOn).mul continuousOn_const)
  have hghi_cont : ContinuousOn ghi (Set.Icc 0 1) :=
    ((continuous_trap 0 1 δ).continuousOn.mul hf).add
      ((continuousOn_const.sub (continuous_trap 0 1 δ).continuousOn).mul continuousOn_const)
  have hglo_01 : glo 0 = glo 1 := by simp [glo, hχ0, hχ1]
  have hghi_01 : ghi 0 = ghi 1 := by simp [ghi, hχ0, hχ1]
  have hle_lo : ∀ t ∈ Set.Icc (0 : ℝ) 1, glo t ≤ f t := by
    intro t ht
    have hχ0' : 0 ≤ χ t := trap_nonneg 0 1 δ t
    have hχ1' : χ t ≤ 1 := trap_le_one 0 1 δ t
    have hft := (hf_bd t ht).1
    dsimp only [glo]; nlinarith
  have hle_hi : ∀ t ∈ Set.Icc (0 : ℝ) 1, f t ≤ ghi t := by
    intro t ht
    have hχ0' : 0 ≤ χ t := trap_nonneg 0 1 δ t
    have hχ1' : χ t ≤ 1 := trap_le_one 0 1 δ t
    have hft := (hf_bd t ht).2
    dsimp only [ghi]; nlinarith
  have hint_diff : ∫ t in (0 : ℝ)..1, (ghi t - glo t) ≤ 4 * M * δ := by
    have heq : ∀ t, ghi t - glo t = (2 * M) * (1 - χ t) := fun t => by dsimp only [ghi, glo]; ring
    simp_rw [heq]
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_trap 0 1 δ).continuousOn.intervalIntegrable]
    have h1 : ∫ _t in (0 : ℝ)..1, (1 : ℝ) = 1 := by
      rw [intervalIntegral.integral_const]; norm_num
    have h2 : 1 - 2 * δ ≤ ∫ t in (0 : ℝ)..1, χ t := by
      have := integral_trap_ge (le_refl 0) (by norm_num) (le_refl 1) hδ_pos
      dsimp only [χ]; linarith
    rw [h1]; nlinarith
  have hf_int : IntervalIntegrable f volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hglo_int : IntervalIntegrable glo volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hghi_int : IntervalIntegrable ghi volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rwa [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hint_lo_le : ∫ t in (0 : ℝ)..1, glo t ≤ ∫ t in (0 : ℝ)..1, f t :=
    intervalIntegral.integral_mono_on (by norm_num) hglo_int hf_int hle_lo
  have hint_le_hi : ∫ t in (0 : ℝ)..1, f t ≤ ∫ t in (0 : ℝ)..1, ghi t :=
    intervalIntegral.integral_mono_on (by norm_num) hf_int hghi_int hle_hi
  have hint_gap : (∫ t in (0 : ℝ)..1, ghi t) - (∫ t in (0 : ℝ)..1, glo t) ≤ ε / 3 := by
    rw [← intervalIntegral.integral_sub hghi_int hglo_int]
    have h4 : 4 * M * δ ≤ ε / 3 := by
      have := mul_le_mul_of_nonneg_left hδ_le (by positivity : 0 ≤ 4 * M)
      have heq : 4 * M * (ε / (12 * M)) = ε / 3 := by field_simp [hM_pos.ne']; ring
      linarith
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 (weyl_tendsto_periodic_Icc hα hglo_cont hglo_01)
    (ε / 3) (by linarith)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 (weyl_tendsto_periodic_Icc hα hghi_cont hghi_01)
    (ε / 3) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have h1 := abs_lt.1 (by simpa [Real.dist_eq, one_div] using hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN))
  have h2 := abs_lt.1 (by simpa [Real.dist_eq, one_div] using hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN))
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hsum_lo : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, glo (Int.fract ((n : ℝ) * α)) ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (Int.fract ((n : ℝ) * α)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) hN_nonneg
    exact hle_lo _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  have hsum_hi : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, f (Int.fract ((n : ℝ) * α)) ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ghi (Int.fract ((n : ℝ) * α)) := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => ?_) hN_nonneg
    exact hle_hi _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  rw [Real.dist_eq, one_div, abs_lt]
  constructor <;> linarith

/-! ### Step 4: Natural density of intervals for `Int.fract (n * α)` -/

/-- Natural density of `{n ∈ {1, ..., N} | Int.fract (n * α) ∈ s}` for any `s` with
`Set.Ioo a b ⊆ s ⊆ Set.Icc a b` (`0 ≤ a ≤ b ≤ 1`) is `b - a`. -/
theorem weyl_density_between {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    {s : Set ℝ} [DecidablePred (· ∈ s)]
    (hlo : Set.Ioo a b ⊆ s) (hhi : s ⊆ Set.Icc a b) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * α) ∈ s)).card : ℝ) / (N : ℝ))
      atTop (nhds (b - a)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set δ : ℝ := ε / 8
  have hδ_pos : 0 < δ := by positivity
  let glo : ℝ → ℝ := trap a b δ
  let ghi : ℝ → ℝ := fun t => 1 - trap 0 a δ t - trap b 1 δ t
  have hglo_01 : glo 0 = glo 1 := by
    dsimp only [glo]
    rw [trap_eq_zero_of_le_left hδ_pos ha, trap_eq_zero_of_ge_right hδ_pos hb]
  have hghi_01 : ghi 0 = ghi 1 := by
    dsimp only [ghi]
    rw [trap_eq_zero_of_le_left hδ_pos le_rfl, trap_eq_zero_of_le_left hδ_pos (by linarith),
      trap_eq_zero_of_ge_right hδ_pos (by linarith), trap_eq_zero_of_ge_right hδ_pos le_rfl]
  have hglo_le : ∀ t : ℝ, glo t ≤ if t ∈ s then (1 : ℝ) else 0 := by
    intro t
    by_cases ht : t ∈ s
    · rw [if_pos ht]; exact trap_le_one a b δ t
    · rw [if_neg ht]
      have hnot : t ∉ Set.Ioo a b := fun h => ht (hlo h)
      simp only [Set.mem_Ioo, not_and_or, not_lt] at hnot
      dsimp only [glo]
      rcases hnot with h1 | h2
      · rw [trap_eq_zero_of_le_left hδ_pos h1]
      · rw [trap_eq_zero_of_ge_right hδ_pos h2]
  have hle_ghi : ∀ t : ℝ, (if t ∈ s then (1 : ℝ) else 0) ≤ ghi t := by
    intro t
    by_cases ht : t ∈ s
    · rw [if_pos ht]
      have hcc := hhi ht
      dsimp only [ghi]
      rw [trap_eq_zero_of_ge_right hδ_pos hcc.1, trap_eq_zero_of_le_left hδ_pos hcc.2]
      norm_num
    · rw [if_neg ht]
      dsimp only [ghi]
      by_cases hta : t ≤ a
      · rw [trap_eq_zero_of_le_left hδ_pos (le_trans hta hab)]
        linarith [trap_le_one 0 a δ t]
      · push Not at hta
        rw [trap_eq_zero_of_ge_right hδ_pos hta.le]
        linarith [trap_le_one b 1 δ t]
  have hint_lo : b - a - 2 * δ ≤ ∫ t in (0 : ℝ)..1, glo t :=
    integral_trap_ge ha hab hb hδ_pos
  have hint_hi : ∫ t in (0 : ℝ)..1, ghi t ≤ b - a + 4 * δ := by
    dsimp only [ghi]
    rw [intervalIntegral.integral_sub
        (intervalIntegrable_const.sub (continuous_trap 0 a δ).continuousOn.intervalIntegrable)
        (continuous_trap b 1 δ).continuousOn.intervalIntegrable,
      intervalIntegral.integral_sub intervalIntegrable_const
        (continuous_trap 0 a δ).continuousOn.intervalIntegrable]
    have h1 : ∫ _t in (0 : ℝ)..1, (1 : ℝ) = 1 := by
      rw [intervalIntegral.integral_const]; norm_num
    have h2 := integral_trap_ge (le_refl 0) ha (le_trans hab hb) hδ_pos
    have h3 := integral_trap_ge (le_trans ha hab) hb (le_refl 1) hδ_pos
    linarith
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1
    (weyl_tendsto_periodic_Icc hα (continuous_trap a b δ).continuousOn hglo_01) (ε / 4) (by linarith)
  have hghi_cont : ContinuousOn ghi (Set.Icc 0 1) :=
    (continuousOn_const.sub (continuous_trap 0 a δ).continuousOn).sub
      (continuous_trap b 1 δ).continuousOn
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1
    (weyl_tendsto_periodic_Icc hα hghi_cont hghi_01) (ε / 4) (by linarith)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  have h1 := abs_lt.1 (by simpa [Real.dist_eq, one_div] using hN₁ N (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN))
  have h2 := abs_lt.1 (by simpa [Real.dist_eq, one_div] using hN₂ N (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN))
  have hcard : (((Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * α) ∈ s)).card : ℝ) / (N : ℝ) =
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (if Int.fract ((n : ℝ) * α) ∈ s then (1 : ℝ) else 0) := by
    rw [Finset.sum_boole, inv_mul_eq_div]
  have hN_nonneg : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hsum_lo : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, glo (Int.fract ((n : ℝ) * α)) ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, (if Int.fract ((n : ℝ) * α) ∈ s then (1 : ℝ) else 0) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hglo_le _) hN_nonneg
  have hsum_hi : (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N,
      (if Int.fract ((n : ℝ) * α) ∈ s then (1 : ℝ) else 0) ≤
      (N : ℝ)⁻¹ * ∑ n ∈ Finset.Icc 1 N, ghi (Int.fract ((n : ℝ) * α)) :=
    mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun n _ => hle_ghi _) hN_nonneg
  dsimp only [glo] at hsum_lo hint_lo
  have hδ_eq : δ = ε / 8 := rfl
  rw [hcard, Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Natural density of `{n ≥ 1 | Int.fract (n * α) ∈ [a, b]}` is `b - a`. -/
theorem weyl_density_Icc {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * α) ∈ Set.Icc a b)).card : ℝ) / (N : ℝ))
      atTop (nhds (b - a)) := by
  convert weyl_density_between hα ha hab hb Set.Ioo_subset_Icc_self Set.Subset.rfl

/-- Natural density of `{n ≥ 1 | Int.fract (n * α) ∈ (a, b)}` is `b - a`. -/
theorem weyl_density_Ioo {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * α) ∈ Set.Ioo a b)).card : ℝ) / (N : ℝ))
      atTop (nhds (b - a)) := by
  convert weyl_density_between hα ha hab hb Set.Subset.rfl Set.Ioo_subset_Icc_self

/-- Natural density of `{n ≥ 1 | Int.fract (n * α) ∈ [a, b)}` is `b - a`. -/
theorem weyl_density_Ico {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * α) ∈ Set.Ico a b)).card : ℝ) / (N : ℝ))
      atTop (nhds (b - a)) := by
  convert weyl_density_between hα ha hab hb Set.Ioo_subset_Ico_self Set.Ico_subset_Icc_self

/-- Natural density of `{n ≥ 1 | Int.fract (n * α) ∈ (a, b]}` is `b - a`. -/
theorem weyl_density_Ioc {α : ℝ} (hα : Irrational α) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    Tendsto
      (fun N : ℕ =>
        (((Finset.Icc 1 N).filter (fun n : ℕ => Int.fract ((n : ℝ) * α) ∈ Set.Ioc a b)).card : ℝ) / (N : ℝ))
      atTop (nhds (b - a)) := by
  convert weyl_density_between hα ha hab hb Set.Ioo_subset_Ioc_self Set.Ioc_subset_Icc_self

/-- `√8` is irrational. -/
theorem irrational_sqrt_eight : Irrational (Real.sqrt 8) := by
  have h2 : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have h8 : Real.sqrt 8 = (2 : ℚ) * Real.sqrt 2 := by
    push_cast
    rw [show (8 : ℝ) = 2 ^ 2 * 2 by norm_num, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [h8]
  exact h2.ratCast_mul (by norm_num)

end LatticeDisk.Maximisers.Weyl
