import LatticeDisk.Slope.Geometry
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Average rank over uniform centres (`thm:slope-consequences` (c))

Establishes Part (c) of Theorem `thm:slope-consequences` in `paper/main.tex`:
- Measurability of `(a, b) ↦ rank_F D_ρ(a, b)` on `ℝ × ℝ` and integrability on `Ω = [0, 1/2]²`
  and `[0, 1)²`.
- Equivalence of the uniform average over `Ω = [0, 1/2]²` and over `[0, 1)²`.
- Exact evaluation `∫₀¹ ∫₀¹ √(x² + y²) dy dx = (√2 + ln(1 + √2)) / 3`, giving
  `⨍_{(a,b) ∈ Ω} c(a, b) = 4 - (4/3) (√2 + ln(1 + √2))`.
- Uniform `O(ρ^(2/3))` bound for `E_{(a,b)}[rank_F D_ρ(a, b)]` over both `Ω` and `[0, 1)²`.
- Certified numerical approximation `|4 - (4/3)(√2 + ln(1 + √2)) - 0.9392171341| < 5e-11`.
-/

namespace LatticeDisk.Slope

open LatticeDisk MeasureTheory Filter Topology

/-- The unit square `[0, 1)² ⊆ ℝ × ℝ`. -/
def unitSquare : Set (ℝ × ℝ) :=
  Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1

/-- Real-valued rank as a function of the centre `(a, b)`. -/
noncomputable def rankFun (F : Type*) [Field F] (ρ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)

/-- The exact average slope constant `4 - (4/3) (√2 + ln(1 + √2))`. -/
noncomputable def avgSlope : ℝ :=
  4 - (4 / 3 : ℝ) * (Real.sqrt 2 + Real.log (1 + Real.sqrt 2))

/-! ### Symmetry, measurability, and integrability of `rankFun` -/

lemma rankFun_one_sub_fst (F : Type*) [Field F] (ρ a b : ℝ) :
    rankFun F ρ (1 - a, b) = rankFun F ρ (a, b) := by
  unfold rankFun
  rw [eRank_disk, eRank_disk]
  have h1 : folded (1 - a) = folded a := by
    have : 1 - a = -a + (1 : ℤ) := by push_cast; ring
    rw [this, folded_add_int, folded_neg]
  rw [corners_congr h1 rfl]

lemma rankFun_one_sub_snd (F : Type*) [Field F] (ρ a b : ℝ) :
    rankFun F ρ (a, 1 - b) = rankFun F ρ (a, b) := by
  unfold rankFun
  rw [eRank_disk, eRank_disk]
  have h1 : folded (1 - b) = folded b := by
    have : 1 - b = -b + (1 : ℤ) := by push_cast; ring
    rw [this, folded_add_int, folded_neg]
  rw [corners_congr rfl h1]

/-- For every field `F` and real `ρ`, the rank `(a, b) ↦ rank_F D_ρ(a, b)` is measurable on `ℝ × ℝ`. -/
theorem measurable_rankFun (F : Type*) [Field F] (ρ : ℝ) :
    Measurable (rankFun F ρ) := by
  classical
  intro s _
  let B : ℕ → Set (ℝ × ℝ) := fun N => Set.Icc (-(N : ℝ)) (N : ℝ) ×ˢ Set.Icc (-(N : ℝ)) (N : ℝ)
  have hcov : rankFun F ρ ⁻¹' s = ⋃ N : ℕ, (B N ∩ rankFun F ρ ⁻¹' s) := by
    ext p
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, B, Set.mem_prod, Set.mem_Icc]
    constructor
    · intro hp
      obtain ⟨N, hN⟩ := exists_nat_ge (max |p.1| |p.2|)
      have h1 : |p.1| ≤ (N : ℝ) := le_trans (le_max_left _ _) hN
      have h2 : |p.2| ≤ (N : ℝ) := le_trans (le_max_right _ _) hN
      exact ⟨N, ⟨abs_le.mp h1, abs_le.mp h2⟩, hp⟩
    · rintro ⟨_, _, hp⟩; exact hp
  rw [hcov]
  refine MeasurableSet.iUnion fun N => ?_
  let M : ℤ := ⌈(N : ℝ) + |ρ|⌉
  let S₀ : Finset (ℤ × ℤ) := Finset.Icc (-M) M ×ˢ Finset.Icc (-M) M
  let E : Finset (ℤ × ℤ) → Set (ℝ × ℝ) := fun T =>
    B N ∩
    (⋂ q ∈ T, {p : ℝ × ℝ | ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2 ≤ ρ ^ 2}) ∩
    (⋂ q ∈ S₀ \ T, {p : ℝ × ℝ | ρ ^ 2 < ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2})
  have hE_meas : ∀ T : Finset (ℤ × ℤ), MeasurableSet (E T) := by
    intro T
    have hB : MeasurableSet (B N) := measurableSet_Icc.prod measurableSet_Icc
    have h1 : MeasurableSet
        (⋂ q ∈ T, {p : ℝ × ℝ | ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2 ≤ ρ ^ 2}) := by
      refine Finset.measurableSet_biInter T fun q _ => ?_
      have hcl : IsClosed {p : ℝ × ℝ | ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2 ≤ ρ ^ 2} :=
        isClosed_le (by fun_prop) continuous_const
      exact hcl.measurableSet
    have h2 : MeasurableSet
        (⋂ q ∈ S₀ \ T, {p : ℝ × ℝ | ρ ^ 2 < ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2}) := by
      refine Finset.measurableSet_biInter (S₀ \ T) fun q _ => ?_
      have hop : IsOpen {p : ℝ × ℝ | ρ ^ 2 < ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2} :=
        isOpen_lt continuous_const (by fun_prop)
      exact hop.measurableSet
    exact (hB.inter h1).inter h2
  have hsupport_eq : ∀ T ∈ S₀.powerset, ∀ p ∈ E T, support ρ p.1 p.2 = (T : Set (ℤ × ℤ)) := by
    intro T hT p hp
    have hTsub : T ⊆ S₀ := Finset.mem_powerset.mp hT
    obtain ⟨⟨hpB, hpin⟩, hpout⟩ := hp
    ext q
    simp only [Finset.mem_coe]
    constructor
    · intro hq
      have hq1 : ((q.1 : ℝ) - p.1) ^ 2 ≤ ρ ^ 2 := by
        have := hq; unfold support at this; simp only [Set.mem_ofPred_eq] at this
        nlinarith [sq_nonneg ((q.2 : ℝ) - p.2)]
      have hq2 : ((q.2 : ℝ) - p.2) ^ 2 ≤ ρ ^ 2 := by
        have := hq; unfold support at this; simp only [Set.mem_ofPred_eq] at this
        nlinarith [sq_nonneg ((q.1 : ℝ) - p.1)]
      have habs1 : |(q.1 : ℝ) - p.1| ≤ |ρ| := by rwa [← sq_le_sq]
      have habs2 : |(q.2 : ℝ) - p.2| ≤ |ρ| := by rwa [← sq_le_sq]
      have hp1 : |p.1| ≤ (N : ℝ) := abs_le.mpr hpB.1
      have hp2 : |p.2| ≤ (N : ℝ) := abs_le.mpr hpB.2
      have hq1_abs : |(q.1 : ℝ)| ≤ (M : ℝ) := by
        have htri : |(q.1 : ℝ)| ≤ |(q.1 : ℝ) - p.1| + |p.1| := by
          simpa using abs_add_le ((q.1 : ℝ) - p.1) p.1
        have hM : (N : ℝ) + |ρ| ≤ (M : ℝ) := Int.le_ceil _
        linarith
      have hq2_abs : |(q.2 : ℝ)| ≤ (M : ℝ) := by
        have htri : |(q.2 : ℝ)| ≤ |(q.2 : ℝ) - p.2| + |p.2| := by
          simpa using abs_add_le ((q.2 : ℝ) - p.2) p.2
        have hM : (N : ℝ) + |ρ| ≤ (M : ℝ) := Int.le_ceil _
        linarith
      have hqS : q ∈ S₀ := by
        simp only [S₀, Finset.mem_product, Finset.mem_Icc]
        have h1' := abs_le.mp hq1_abs
        have h2' := abs_le.mp hq2_abs
        exact ⟨⟨by exact_mod_cast h1'.1, by exact_mod_cast h1'.2⟩,
               ⟨by exact_mod_cast h2'.1, by exact_mod_cast h2'.2⟩⟩
      by_contra hqT
      have hqdiff : q ∈ S₀ \ T := Finset.mem_sdiff.mpr ⟨hqS, hqT⟩
      have hgt : ρ ^ 2 < ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2 := by
        have := Set.mem_iInter₂.mp hpout q hqdiff
        simpa using this
      have hle : ((q.1 : ℝ) - p.1) ^ 2 + ((q.2 : ℝ) - p.2) ^ 2 ≤ ρ ^ 2 := hq
      linarith
    · intro hqT
      have := Set.mem_iInter₂.mp hpin q hqT
      simpa [support] using this
  have hconst : ∀ T ∈ S₀.powerset, ∀ p₁ ∈ E T, ∀ p₂ ∈ E T, rankFun F ρ p₁ = rankFun F ρ p₂ := by
    intro T hT p₁ hp₁ p₂ hp₂
    have hs1 := hsupport_eq T hT p₁ hp₁
    have hs2 := hsupport_eq T hT p₂ hp₂
    have hdisk : disk F ρ p₁.1 p₁.2 = disk F ρ p₂.1 p₂.2 := by
      ext i j
      simp only [disk, hs1, hs2]
    simp only [rankFun, hdisk]
  have hpiece : B N ∩ rankFun F ρ ⁻¹' s =
      ⋃ T ∈ S₀.powerset.filter (fun T => ∃ p ∈ E T, rankFun F ρ p ∈ s), E T := by
    ext p
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_iUnion, Finset.mem_filter,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hpB, hps⟩
      let T := S₀.filter (fun q => q ∈ support ρ p.1 p.2)
      have hTsub : T ⊆ S₀ := Finset.filter_subset _ _
      have hpE : p ∈ E T := by
        refine ⟨⟨hpB, Set.mem_iInter₂.mpr fun q hq => ?_⟩, Set.mem_iInter₂.mpr fun q hq => ?_⟩
        · have := (Finset.mem_filter.mp hq).2
          simpa [support] using this
        · have hq1 := Finset.mem_sdiff.mp hq
          have hqnot : q ∉ support ρ p.1 p.2 := fun h => hq1.2 (Finset.mem_filter.mpr ⟨hq1.1, h⟩)
          unfold support at hqnot
          simpa only [Set.mem_ofPred_eq, not_le] using hqnot
      exact ⟨T, ⟨hTsub, p, hpE, hps⟩, hpE⟩
    · rintro ⟨T, ⟨hTsub, p₀, hp₀E, hp₀s⟩, hpE⟩
      refine ⟨hpE.1.1, ?_⟩
      rw [hconst T (Finset.mem_powerset.mpr hTsub) p hpE p₀ hp₀E]
      exact hp₀s
  rw [hpiece]
  exact Finset.measurableSet_biUnion _ fun T _ => hE_meas T

lemma integrableOn_rankFun_of_ge_one (F : Type*) [Field F] {ρ : ℝ} (hρ : 1 ≤ ρ)
    {s : Set (ℝ × ℝ)} (hs : volume s < ⊤) :
    IntegrableOn (rankFun F ρ) s volume := by
  refine Integrable.mono' (g := fun _ : ℝ × ℝ => (4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3))
    (integrableOn_const (hs := hs.ne)) (measurable_rankFun F ρ).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
  obtain ⟨a', ha', b', hb', heq⟩ := exists_reduced_centre p.1 p.2
  have hr : rankFun F ρ p = rankFun F ρ (a', b') := by
    unfold rankFun; rw [heq ρ F]
  rw [hr]
  have h1 := (abs_le.mp (uniform_slope_explicit hρ ha' hb' F)).2
  have h2 := slope_le_max ⟨ha', hb'⟩
  have hρ0 : 0 ≤ ρ := by linarith
  unfold rankFun
  nlinarith

lemma volume_omega_real : (volume : Measure (ℝ × ℝ)).real Omega = 1 / 4 := by
  unfold Omega
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

lemma volume_unitSquare_real : (volume : Measure (ℝ × ℝ)).real unitSquare = 1 := by
  unfold unitSquare
  rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  norm_num

lemma volume_omega_lt_top : (volume : Measure (ℝ × ℝ)) Omega < ⊤ := by
  unfold Omega
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma volume_unitSquare_lt_top : (volume : Measure (ℝ × ℝ)) unitSquare < ⊤ := by
  unfold unitSquare
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Equivalence of uniform average over `Ω = [0, 1/2]²` and over `[0, 1)²` for `rankFun`. -/
theorem average_rankFun_omega_eq_unitSquare (F : Type*) [Field F] {ρ : ℝ} (hρ : 1 ≤ ρ) :
    ⨍ p in Omega, rankFun F ρ p ∂volume = ⨍ p in unitSquare, rankFun F ρ p ∂volume := by
  rw [setAverage_eq, setAverage_eq, volume_omega_real, volume_unitSquare_real]
  simp only [smul_eq_mul, inv_one, one_mul, one_div, inv_inv]
  have hint_sq : IntegrableOn (rankFun F ρ) unitSquare volume :=
    integrableOn_rankFun_of_ge_one F hρ volume_unitSquare_lt_top
  have hint_om : IntegrableOn (rankFun F ρ) Omega volume :=
    integrableOn_rankFun_of_ge_one F hρ volume_omega_lt_top
  have hprod_om : ∫ p in Omega, rankFun F ρ p ∂volume =
      ∫ a in (0 : ℝ)..(1 / 2), ∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b) := by
    unfold Omega
    rw [Measure.volume_eq_prod,
      setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint_om)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  have hprod_sq : ∫ p in unitSquare, rankFun F ρ p ∂volume =
      ∫ a in (0 : ℝ)..1, ∫ b in (0 : ℝ)..1, rankFun F ρ (a, b) := by
    unfold unitSquare
    rw [Measure.volume_eq_prod,
      setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint_sq)]
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [MeasureTheory.integral_Ico_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [hprod_om, hprod_sq]
  -- Each 1D slice is integrable (bounded measurable function on [0, 1])
  have hslice_int : ∀ a : ℝ, ∀ u v : ℝ, u ≤ v →
      IntervalIntegrable (fun b => rankFun F ρ (a, b)) volume u v := by
    intro a u v huv
    have hmeas : Measurable (fun b : ℝ => rankFun F ρ (a, b)) :=
      (measurable_rankFun F ρ).comp (measurable_const.prodMk measurable_id)
    have hbound : ∀ b : ℝ, ‖rankFun F ρ (a, b)‖ ≤
        (4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3) := by
      intro b
      rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
      obtain ⟨a', ha', b', hb', heq⟩ := exists_reduced_centre a b
      have hr : rankFun F ρ (a, b) = rankFun F ρ (a', b') := by unfold rankFun; rw [heq ρ F]
      rw [hr]
      have h1 := (abs_le.mp (uniform_slope_explicit hρ ha' hb' F)).2
      have h2 := slope_le_max ⟨ha', hb'⟩
      unfold rankFun
      nlinarith
    have hint_Ioc : IntegrableOn (fun b => rankFun F ρ (a, b)) (Set.Ioc u v) volume :=
      Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
    exact intervalIntegrable_iff_integrableOn_Ioc_of_le huv |>.mpr hint_Ioc
  have hinner : ∀ a : ℝ, ∫ b in (0 : ℝ)..1, rankFun F ρ (a, b) =
      2 * ∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b) := by
    intro a
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hslice_int a 0 (1 / 2) (by norm_num)) (hslice_int a (1 / 2) 1 (by norm_num))]
    have hsym : ∫ b in (1 / 2 : ℝ)..1, rankFun F ρ (a, b) =
        ∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b) := by
      have hcomp := intervalIntegral.integral_comp_sub_left
        (f := fun b => rankFun F ρ (a, b)) (a := (0 : ℝ)) (b := 1 / 2) 1
      norm_num at hcomp
      rw [← hcomp]
      refine intervalIntegral.integral_congr fun b _ => ?_
      exact rankFun_one_sub_snd F ρ a b
    rw [hsym]; ring
  simp_rw [hinner, intervalIntegral.integral_const_mul]
  have houter_int : ∀ u v : ℝ, u ≤ v →
      IntervalIntegrable (fun a => ∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b)) volume u v := by
    intro u v huv
    have hmeas : Measurable (fun a : ℝ => ∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b)) := by
      have heq : (fun a : ℝ => ∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b)) =
          fun a => ∫ b in Set.Ioc (0 : ℝ) (1 / 2), rankFun F ρ (a, b) := by
        ext a; exact intervalIntegral.integral_of_le (by norm_num)
      rw [heq]
      exact (measurable_rankFun F ρ).stronglyMeasurable.integral_prod_right'.measurable
    have hbound : ∀ a : ℝ, ‖∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b)‖ ≤
        (1 / 2) * ((4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3)) := by
      intro a
      rw [intervalIntegral.integral_of_le (by norm_num)]
      have hbd : ∀ b : ℝ, ‖rankFun F ρ (a, b)‖ ≤
          (4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3) := by
        intro b
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        obtain ⟨a', ha', b', hb', heq⟩ := exists_reduced_centre a b
        have hr : rankFun F ρ (a, b) = rankFun F ρ (a', b') := by unfold rankFun; rw [heq ρ F]
        rw [hr]
        have h1 := (abs_le.mp (uniform_slope_explicit hρ ha' hb' F)).2
        have h2 := slope_le_max ⟨ha', hb'⟩
        unfold rankFun
        nlinarith
      calc ‖∫ b in Set.Ioc (0 : ℝ) (1 / 2), rankFun F ρ (a, b)‖
          ≤ ∫ b in Set.Ioc (0 : ℝ) (1 / 2), ‖rankFun F ρ (a, b)‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ _b in Set.Ioc (0 : ℝ) (1 / 2),
              ((4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3)) := by
            refine setIntegral_mono_on ?_ (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun b _ => hbd b
            exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp
              (hslice_int a 0 (1 / 2) (by norm_num)) |>.norm
        _ = (1 / 2) * ((4 - Real.sqrt 8) * ρ + 13216 * ρ ^ ((2 : ℝ) / 3)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc]
            norm_num
    have hint_Ioc : IntegrableOn (fun a => ∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b))
        (Set.Ioc u v) volume :=
      Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
    exact intervalIntegrable_iff_integrableOn_Ioc_of_le huv |>.mpr hint_Ioc
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (houter_int 0 (1 / 2) (by norm_num)) (houter_int (1 / 2) 1 (by norm_num))]
  have hsym_outer : ∫ a in (1 / 2 : ℝ)..1, (∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b)) =
      ∫ a in (0 : ℝ)..(1 / 2), (∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b)) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (f := fun a => ∫ b in (0 : ℝ)..(1 / 2), rankFun F ρ (a, b)) (a := (0 : ℝ)) (b := 1 / 2) 1
    norm_num at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun a _ => ?_
    refine intervalIntegral.integral_congr fun b _ => ?_
    exact rankFun_one_sub_fst F ρ a b
  rw [hsym_outer]
  ring

/-! ### Exact evaluation of `∫₀¹ ∫₀¹ √(x² + y²) dy dx` and average of `slope` -/

private lemma hasDerivAt_innerAnti {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    HasDerivAt
      (fun t : ℝ => (t * Real.sqrt (x ^ 2 + t ^ 2) +
        x ^ 2 * Real.log (t + Real.sqrt (x ^ 2 + t ^ 2))) / 2)
      (Real.sqrt (x ^ 2 + y ^ 2)) y := by
  have hpos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hs_pos : 0 < Real.sqrt (x ^ 2 + y ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hpos.le
  have harg_pos : 0 < y + Real.sqrt (x ^ 2 + y ^ 2) := by linarith
  have hd_sq : HasDerivAt (fun t : ℝ => Real.sqrt (x ^ 2 + t ^ 2))
      (y / Real.sqrt (x ^ 2 + y ^ 2)) y := by
    have h1 : HasDerivAt (fun t : ℝ => x ^ 2 + t ^ 2) (2 * y) y := by
      simpa using (hasDerivAt_pow 2 y).const_add (x ^ 2)
    have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp y h1
    refine h2.congr_deriv ?_
    field_simp [hs_pos.ne']
  have hd1 : HasDerivAt (fun t : ℝ => t * Real.sqrt (x ^ 2 + t ^ 2))
      (1 * Real.sqrt (x ^ 2 + y ^ 2) + y * (y / Real.sqrt (x ^ 2 + y ^ 2))) y :=
    (hasDerivAt_id y).mul hd_sq
  have hd_log : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (x ^ 2 + t ^ 2)))
      ((1 + y / Real.sqrt (x ^ 2 + y ^ 2)) / (y + Real.sqrt (x ^ 2 + y ^ 2))) y :=
    ((hasDerivAt_id y).add hd_sq).log harg_pos.ne'
  have hd2 := hd_log.const_mul (x ^ 2)
  have hd := (hd1.add hd2).div_const 2
  refine hd.congr_deriv ?_
  field_simp [hs_pos.ne', harg_pos.ne']
  nlinarith [hsq]

private lemma inner_integral_sqrt {x : ℝ} (hx : 0 < x) :
    ∫ y in (0 : ℝ)..1, Real.sqrt (x ^ 2 + y ^ 2) =
      (Real.sqrt (x ^ 2 + 1) + x ^ 2 * (Real.log (1 + Real.sqrt (x ^ 2 + 1)) - Real.log x)) / 2 := by
  have hint : IntervalIntegrable (fun y : ℝ => Real.sqrt (x ^ 2 + y ^ 2)) volume 0 1 :=
    (Continuous.continuousOn (by fun_prop)).intervalIntegrable
  have hderiv : ∀ y ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => (t * Real.sqrt (x ^ 2 + t ^ 2) +
        x ^ 2 * Real.log (t + Real.sqrt (x ^ 2 + t ^ 2))) / 2)
        (Real.sqrt (x ^ 2 + y ^ 2)) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hy
    exact hasDerivAt_innerAnti hx hy.1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h0 : Real.sqrt (x ^ 2 + (0 : ℝ) ^ 2) = x := by
    rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq hx.le]
  have h1 : (1 : ℝ) ^ 2 = 1 := one_pow 2
  rw [h0, h1, zero_add]
  ring

private lemma hasDerivAt_outerAnti {x : ℝ} (hx : 0 < x) :
    HasDerivAt
      (fun t : ℝ => t * Real.sqrt (t ^ 2 + 1) / 3 +
        Real.log (t + Real.sqrt (t ^ 2 + 1)) / 6 +
        t ^ 3 * (Real.log (1 + Real.sqrt (t ^ 2 + 1)) - Real.log t) / 6)
      ((Real.sqrt (x ^ 2 + 1) + x ^ 2 * (Real.log (1 + Real.sqrt (x ^ 2 + 1)) - Real.log x)) / 2) x := by
  have hpos : 0 < x ^ 2 + 1 := by positivity
  have hs_pos : 0 < Real.sqrt (x ^ 2 + 1) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (x ^ 2 + 1) ^ 2 = x ^ 2 + 1 := Real.sq_sqrt hpos.le
  have harg1 : 0 < x + Real.sqrt (x ^ 2 + 1) := by linarith
  have harg2 : 0 < 1 + Real.sqrt (x ^ 2 + 1) := by linarith
  have hd_sq : HasDerivAt (fun t : ℝ => Real.sqrt (t ^ 2 + 1))
      (x / Real.sqrt (x ^ 2 + 1)) x := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 + 1) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x).add_const (1 : ℝ)
    have h2 := (Real.hasDerivAt_sqrt hpos.ne').comp x h1
    refine h2.congr_deriv ?_
    field_simp [hs_pos.ne']
  have hd1 : HasDerivAt (fun t : ℝ => t * Real.sqrt (t ^ 2 + 1) / 3)
      ((1 * Real.sqrt (x ^ 2 + 1) + x * (x / Real.sqrt (x ^ 2 + 1))) / 3) x :=
    ((hasDerivAt_id x).mul hd_sq).div_const 3
  have hd2 : HasDerivAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 + 1)) / 6)
      (((1 + x / Real.sqrt (x ^ 2 + 1)) / (x + Real.sqrt (x ^ 2 + 1))) / 6) x :=
    (((hasDerivAt_id x).add hd_sq).log harg1.ne').div_const 6
  have hd_log1 : HasDerivAt (fun t : ℝ => Real.log (1 + Real.sqrt (t ^ 2 + 1)))
      ((x / Real.sqrt (x ^ 2 + 1)) / (1 + Real.sqrt (x ^ 2 + 1))) x := by
    simpa using ((hd_sq.const_add (1 : ℝ)).log harg2.ne')
  have hd_logdiff : HasDerivAt (fun t : ℝ => Real.log (1 + Real.sqrt (t ^ 2 + 1)) - Real.log t)
      ((x / Real.sqrt (x ^ 2 + 1)) / (1 + Real.sqrt (x ^ 2 + 1)) - x⁻¹) x :=
    hd_log1.sub (Real.hasDerivAt_log hx.ne')
  have hd_cube : HasDerivAt (fun t : ℝ => t ^ 3) (3 * x ^ 2) x := by
    simpa using hasDerivAt_pow 3 x
  have hd3 : HasDerivAt
      (fun t : ℝ => t ^ 3 * (Real.log (1 + Real.sqrt (t ^ 2 + 1)) - Real.log t) / 6)
      (((3 * x ^ 2) * (Real.log (1 + Real.sqrt (x ^ 2 + 1)) - Real.log x) +
        x ^ 3 * ((x / Real.sqrt (x ^ 2 + 1)) / (1 + Real.sqrt (x ^ 2 + 1)) - x⁻¹)) / 6) x :=
    (hd_cube.mul hd_logdiff).div_const 6
  have hd := (hd1.fun_add hd2).fun_add hd3
  refine hd.congr_deriv ?_
  have hs1 : (1 * Real.sqrt (x ^ 2 + 1) + x * (x / Real.sqrt (x ^ 2 + 1))) / 3 =
      (2 * x ^ 2 + 1) / (3 * Real.sqrt (x ^ 2 + 1)) := by
    field_simp [hs_pos.ne']; nlinarith [hsq]
  have hs2 : (1 + x / Real.sqrt (x ^ 2 + 1)) / (x + Real.sqrt (x ^ 2 + 1)) / 6 =
      1 / (6 * Real.sqrt (x ^ 2 + 1)) := by
    field_simp [hs_pos.ne', harg1.ne']; ring
  have hs3 : x ^ 3 * (x / Real.sqrt (x ^ 2 + 1) / (1 + Real.sqrt (x ^ 2 + 1)) - x⁻¹) / 6 =
      -x ^ 2 / (6 * Real.sqrt (x ^ 2 + 1)) := by
    have hinner : x / Real.sqrt (x ^ 2 + 1) / (1 + Real.sqrt (x ^ 2 + 1)) - x⁻¹ =
        -1 / (x * Real.sqrt (x ^ 2 + 1)) := by
      field_simp [hs_pos.ne', harg2.ne', hx.ne']; nlinarith [hsq]
    rw [hinner]
    field_simp [hs_pos.ne', hx.ne']
  have hdiv3 :
      (3 * x ^ 2 * (Real.log (1 + Real.sqrt (x ^ 2 + 1)) - Real.log x) +
        x ^ 3 * (x / Real.sqrt (x ^ 2 + 1) / (1 + Real.sqrt (x ^ 2 + 1)) - x⁻¹)) / 6 =
      3 * x ^ 2 * (Real.log (1 + Real.sqrt (x ^ 2 + 1)) - Real.log x) / 6 +
        x ^ 3 * (x / Real.sqrt (x ^ 2 + 1) / (1 + Real.sqrt (x ^ 2 + 1)) - x⁻¹) / 6 :=
    add_div _ _ _
  rw [hs1, hs2, hdiv3, hs3]
  field_simp [hs_pos.ne']
  nlinarith [hsq]

private lemma tendsto_cube_mul_log_zero :
    Tendsto (fun x : ℝ => x ^ 3 * Real.log x) (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
  have hle : ∀ x ∈ Set.Icc (0 : ℝ) 1, |x ^ 3 * Real.log x| ≤ x ^ 2 := by
    intro x hx
    by_cases hx0 : x = 0
    · simp [hx0]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hlog_nonpos : Real.log x ≤ 0 := Real.log_nonpos hx_pos.le hx.2
      have hlog_inv : -Real.log x ≤ x⁻¹ := by
        rw [← Real.log_inv]
        linarith [Real.log_le_sub_one_of_pos (inv_pos.mpr hx_pos)]
      rw [abs_mul, abs_of_nonneg (pow_nonneg hx_pos.le 3), abs_of_nonpos hlog_nonpos]
      calc x ^ 3 * (-Real.log x)
          ≤ x ^ 3 * x⁻¹ := mul_le_mul_of_nonneg_left hlog_inv (pow_nonneg hx_pos.le 3)
        _ = x ^ 2 := by field_simp [hx_pos.ne']
  have hsq : Tendsto (fun x : ℝ => x ^ 2) (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
    have hc : Continuous (fun x : ℝ => x ^ 2) := by fun_prop
    have ht : Tendsto (fun x : ℝ => x ^ 2) (nhds 0) (nhds ((0 : ℝ) ^ 2)) := hc.continuousAt.tendsto
    simpa using ht.mono_left nhdsWithin_le_nhds
  refine squeeze_zero_norm' ?_ hsq
  filter_upwards [self_mem_nhdsWithin] with x hx
  simpa [Real.norm_eq_abs] using hle x hx

/-- Exact 2D integral `∫₀¹ ∫₀¹ √(x² + y²) dy dx = (√2 + ln(1 + √2)) / 3`. -/
theorem integral_sqrt_unitSquare :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, Real.sqrt (x ^ 2 + y ^ 2) =
      (Real.sqrt 2 + Real.log (1 + Real.sqrt 2)) / 3 := by
  let G : ℝ → ℝ := fun t =>
    t * Real.sqrt (t ^ 2 + 1) / 3 +
    Real.log (t + Real.sqrt (t ^ 2 + 1)) / 6 +
    t ^ 3 * (Real.log (1 + Real.sqrt (t ^ 2 + 1)) - Real.log t) / 6
  let I : ℝ → ℝ := fun x => ∫ y in (0 : ℝ)..1, Real.sqrt (x ^ 2 + y ^ 2)
  have hI_cont : ContinuousOn I (Set.Icc 0 1) := by
    have hcont : Continuous I := by
      have h2 : Continuous (Function.uncurry fun x y : ℝ => Real.sqrt (x ^ 2 + y ^ 2)) := by
        show Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)); fun_prop
      exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' h2 0 1
    exact hcont.continuousOn
  have hG_cont : ContinuousOn G (Set.Icc 0 1) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      have hG0 : G 0 = 0 := by simp [G]
      rw [ContinuousWithinAt, hG0]
      have h1 : Tendsto (fun t : ℝ => t * Real.sqrt (t ^ 2 + 1) / 3)
          (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
        have hc : Continuous (fun t : ℝ => t * Real.sqrt (t ^ 2 + 1) / 3) := by fun_prop
        have ht := (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1))
        simpa using ht
      have h2 : Tendsto (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 + 1)) / 6)
          (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
        have hf : Continuous (fun t : ℝ => t + Real.sqrt (t ^ 2 + 1)) := by fun_prop
        have hpos : (0 : ℝ) + Real.sqrt ((0 : ℝ) ^ 2 + 1) ≠ 0 := by norm_num
        have hc : ContinuousAt (fun t : ℝ => Real.log (t + Real.sqrt (t ^ 2 + 1)) / 6) 0 :=
          ((hf.continuousAt (x := (0 : ℝ))).log hpos).div_const 6
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1))
      have h3a : Tendsto (fun t : ℝ => t ^ 3 * Real.log (1 + Real.sqrt (t ^ 2 + 1)) / 6)
          (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
        have hf1 : Continuous (fun t : ℝ => t ^ 3) := by fun_prop
        have hf2 : Continuous (fun t : ℝ => 1 + Real.sqrt (t ^ 2 + 1)) := by fun_prop
        have hpos : (1 : ℝ) + Real.sqrt ((0 : ℝ) ^ 2 + 1) ≠ 0 := by norm_num
        have hc : ContinuousAt (fun t : ℝ => t ^ 3 * Real.log (1 + Real.sqrt (t ^ 2 + 1)) / 6) 0 :=
          ((hf1.continuousAt (x := (0 : ℝ))).mul ((hf2.continuousAt (x := (0 : ℝ))).log hpos)).div_const 6
        simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Icc (0 : ℝ) 1))
      have h3b : Tendsto (fun t : ℝ => t ^ 3 * Real.log t / 6)
          (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
        simpa using tendsto_cube_mul_log_zero.div_const 6
      have h3 : Tendsto (fun t : ℝ => t ^ 3 * (Real.log (1 + Real.sqrt (t ^ 2 + 1)) - Real.log t) / 6)
          (nhdsWithin 0 (Set.Icc 0 1)) (nhds 0) := by
        have hsub := h3a.sub h3b
        simp only [sub_zero] at hsub
        refine hsub.congr fun t => ?_; ring
      simpa using (h1.add h2).add h3
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      exact (hasDerivAt_outerAnti hx_pos).continuousAt.continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt G (I x) x := by
    intro x hx
    dsimp only [I]
    rw [inner_integral_sqrt hx.1]
    exact hasDerivAt_outerAnti hx.1
  have hint : IntervalIntegrable I volume 0 1 :=
    (hI_cont.mono (by rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)])).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by norm_num : (0 : ℝ) ≤ 1)
    hG_cont hderiv hint
  dsimp only [I] at hftc
  rw [hftc]
  dsimp only [G]
  have h1 : (1 : ℝ) ^ 2 + 1 = 2 := by norm_num
  have h0 : (0 : ℝ) ^ 2 + 1 = 1 := by norm_num
  rw [h1, h0]
  norm_num
  ring

/-- Average of `slope` over `Ω = [0, 1/2]²` equals `4 - (4/3) (√2 + ln(1 + √2))`. -/
theorem average_slope_omega :
    ⨍ p in Omega, slope p.1 p.2 ∂volume = avgSlope := by
  rw [setAverage_eq, volume_omega_real]
  simp only [smul_eq_mul, one_div, inv_inv]
  have hint_slope : IntegrableOn (fun p : ℝ × ℝ => slope p.1 p.2) Omega volume :=
    continuous_slope.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hprod : ∫ p in Omega, slope p.1 p.2 ∂volume =
      ∫ a in (0 : ℝ)..(1 / 2), ∫ b in (0 : ℝ)..(1 / 2), slope a b := by
    unfold Omega
    rw [Measure.volume_eq_prod,
      setIntegral_prod _ (by rw [← Measure.volume_eq_prod]; exact hint_slope)]
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
    refine intervalIntegral.integral_congr fun a _ => ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num)]
  rw [hprod]
  -- Evaluate the 4 identical square-root terms via scaling by 2 and reflection
  have hterm : ∀ (f₁ f₂ : ℝ → ℝ),
      (∀ a, f₁ a = 2 * a ∨ f₁ a = 1 - 2 * a) →
      (∀ b, f₂ b = 2 * b ∨ f₂ b = 1 - 2 * b) →
      (∀ a, f₁ a = 2 * a) ∨ (∀ a, f₁ a = 1 - 2 * a) →
      (∀ b, f₂ b = 2 * b) ∨ (∀ b, f₂ b = 1 - 2 * b) →
      4 * ∫ a in (0 : ℝ)..(1 / 2), ∫ b in (0 : ℝ)..(1 / 2), Real.sqrt ((f₁ a) ^ 2 + (f₂ b) ^ 2) =
        (Real.sqrt 2 + Real.log (1 + Real.sqrt 2)) / 3 := by
    intro f₁ f₂ _ _ hf1 hf2
    have hinner : ∀ x : ℝ,
        2 * ∫ b in (0 : ℝ)..(1 / 2), Real.sqrt (x ^ 2 + (f₂ b) ^ 2) =
          ∫ y in (0 : ℝ)..1, Real.sqrt (x ^ 2 + y ^ 2) := by
      intro x
      rcases hf2 with hf2 | hf2
      · simp_rw [hf2]
        have hcomp := intervalIntegral.integral_comp_mul_left
          (f := fun y => Real.sqrt (x ^ 2 + y ^ 2)) (a := (0 : ℝ)) (b := 1 / 2) (c := (2 : ℝ))
          (by norm_num)
        simp only [smul_eq_mul] at hcomp
        norm_num at hcomp
        linarith
      · simp_rw [hf2]
        have hrefl : ∫ b in (0 : ℝ)..(1 / 2), Real.sqrt (x ^ 2 + (1 - 2 * b) ^ 2) =
            ∫ b in (0 : ℝ)..(1 / 2), Real.sqrt (x ^ 2 + (2 * b) ^ 2) := by
          have hcomp := intervalIntegral.integral_comp_sub_left
            (f := fun b => Real.sqrt (x ^ 2 + (2 * b) ^ 2)) (a := (0 : ℝ)) (b := 1 / 2) (1 / 2)
          norm_num at hcomp
          rw [← hcomp]
          refine intervalIntegral.integral_congr fun b _ => ?_
          congr 2; ring
        rw [hrefl]
        have hcomp := intervalIntegral.integral_comp_mul_left
          (f := fun y => Real.sqrt (x ^ 2 + y ^ 2)) (a := (0 : ℝ)) (b := 1 / 2) (c := (2 : ℝ))
          (by norm_num)
        simp only [smul_eq_mul] at hcomp
        norm_num at hcomp
        linarith
    have hstep1 : 4 * ∫ a in (0 : ℝ)..(1 / 2), ∫ b in (0 : ℝ)..(1 / 2),
          Real.sqrt ((f₁ a) ^ 2 + (f₂ b) ^ 2) =
        2 * ∫ a in (0 : ℝ)..(1 / 2), ∫ y in (0 : ℝ)..1, Real.sqrt ((f₁ a) ^ 2 + y ^ 2) := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_assoc, ← intervalIntegral.integral_const_mul]
      congr 1
      refine intervalIntegral.integral_congr fun a _ => hinner (f₁ a)
    rw [hstep1, ← integral_sqrt_unitSquare]
    rcases hf1 with hf1 | hf1
    · simp_rw [hf1]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun x => ∫ y in (0 : ℝ)..1, Real.sqrt (x ^ 2 + y ^ 2))
        (a := (0 : ℝ)) (b := 1 / 2) (c := (2 : ℝ)) (by norm_num)
      simp only [smul_eq_mul] at hcomp
      norm_num at hcomp
      linarith
    · simp_rw [hf1]
      have hrefl : ∫ a in (0 : ℝ)..(1 / 2), ∫ y in (0 : ℝ)..1, Real.sqrt ((1 - 2 * a) ^ 2 + y ^ 2) =
          ∫ a in (0 : ℝ)..(1 / 2), ∫ y in (0 : ℝ)..1, Real.sqrt ((2 * a) ^ 2 + y ^ 2) := by
        have hcomp := intervalIntegral.integral_comp_sub_left
          (f := fun a => ∫ y in (0 : ℝ)..1, Real.sqrt ((2 * a) ^ 2 + y ^ 2))
          (a := (0 : ℝ)) (b := 1 / 2) (1 / 2)
        norm_num at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun a _ => ?_
        refine intervalIntegral.integral_congr fun y _ => ?_
        congr 2; ring
      rw [hrefl]
      have hcomp := intervalIntegral.integral_comp_mul_left
        (f := fun x => ∫ y in (0 : ℝ)..1, Real.sqrt (x ^ 2 + y ^ 2))
        (a := (0 : ℝ)) (b := 1 / 2) (c := (2 : ℝ)) (by norm_num)
      simp only [smul_eq_mul] at hcomp
      norm_num at hcomp
      linarith
  have h1 := hterm (fun a => 2 * a) (fun b => 2 * b)
    (fun _ => Or.inl rfl) (fun _ => Or.inl rfl) (Or.inl fun _ => rfl) (Or.inl fun _ => rfl)
  have h2 := hterm (fun a => 2 * a) (fun b => 1 - 2 * b)
    (fun _ => Or.inl rfl) (fun _ => Or.inr rfl) (Or.inl fun _ => rfl) (Or.inr fun _ => rfl)
  have h3 := hterm (fun a => 1 - 2 * a) (fun b => 2 * b)
    (fun _ => Or.inr rfl) (fun _ => Or.inl rfl) (Or.inr fun _ => rfl) (Or.inl fun _ => rfl)
  have h4 := hterm (fun a => 1 - 2 * a) (fun b => 1 - 2 * b)
    (fun _ => Or.inr rfl) (fun _ => Or.inr rfl) (Or.inr fun _ => rfl) (Or.inr fun _ => rfl)
  have hint_c : ∀ (g : ℝ × ℝ → ℝ), Continuous g →
      ∀ a : ℝ, IntervalIntegrable (fun b => g (a, b)) volume 0 (1 / 2) := by
    intro g hg a
    exact (hg.comp (continuous_const.prodMk continuous_id)).continuousOn.intervalIntegrable
  have hint_o : ∀ (g : ℝ × ℝ → ℝ), Continuous g →
      IntervalIntegrable (fun a => ∫ b in (0 : ℝ)..(1 / 2), g (a, b)) volume 0 (1 / 2) := by
    intro g hg
    have hg' : Continuous (Function.uncurry fun a b => g (a, b)) := hg
    exact (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hg' 0 (1 / 2)).continuousOn.intervalIntegrable
  have hc1 : Continuous (fun p : ℝ × ℝ => Real.sqrt ((2 * p.1) ^ 2 + (2 * p.2) ^ 2)) := by fun_prop
  have hc2 : Continuous (fun p : ℝ × ℝ => Real.sqrt ((2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2)) := by fun_prop
  have hc3 : Continuous (fun p : ℝ × ℝ => Real.sqrt ((1 - 2 * p.1) ^ 2 + (2 * p.2) ^ 2)) := by fun_prop
  have hc4 : Continuous (fun p : ℝ × ℝ => Real.sqrt ((1 - 2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2)) := by fun_prop
  simp_rw [slope_eq]
  have hsplit_inner : ∀ a : ℝ,
      ∫ b in (0 : ℝ)..(1 / 2),
        (4 - (Real.sqrt ((2 * a) ^ 2 + (2 * b) ^ 2) +
              Real.sqrt ((2 * a) ^ 2 + (1 - 2 * b) ^ 2) +
              Real.sqrt ((1 - 2 * a) ^ 2 + (2 * b) ^ 2) +
              Real.sqrt ((1 - 2 * a) ^ 2 + (1 - 2 * b) ^ 2))) =
      2 - ((∫ b in (0 : ℝ)..(1 / 2), Real.sqrt ((2 * a) ^ 2 + (2 * b) ^ 2)) +
           (∫ b in (0 : ℝ)..(1 / 2), Real.sqrt ((2 * a) ^ 2 + (1 - 2 * b) ^ 2)) +
           (∫ b in (0 : ℝ)..(1 / 2), Real.sqrt ((1 - 2 * a) ^ 2 + (2 * b) ^ 2)) +
           (∫ b in (0 : ℝ)..(1 / 2), Real.sqrt ((1 - 2 * a) ^ 2 + (1 - 2 * b) ^ 2))) := by
    intro a
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((((hint_c _ hc1 a).add (hint_c _ hc2 a)).add (hint_c _ hc3 a)).add (hint_c _ hc4 a))]
    rw [intervalIntegral.integral_add
      (((hint_c _ hc1 a).add (hint_c _ hc2 a)).add (hint_c _ hc3 a)) (hint_c _ hc4 a)]
    rw [intervalIntegral.integral_add ((hint_c _ hc1 a).add (hint_c _ hc2 a)) (hint_c _ hc3 a)]
    rw [intervalIntegral.integral_add (hint_c _ hc1 a) (hint_c _ hc2 a)]
    norm_num
  simp_rw [hsplit_inner]
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((((hint_o _ hc1).add (hint_o _ hc2)).add (hint_o _ hc3)).add (hint_o _ hc4))]
  rw [intervalIntegral.integral_add
    (((hint_o _ hc1).add (hint_o _ hc2)).add (hint_o _ hc3)) (hint_o _ hc4)]
  rw [intervalIntegral.integral_add ((hint_o _ hc1).add (hint_o _ hc2)) (hint_o _ hc3)]
  rw [intervalIntegral.integral_add (hint_o _ hc1) (hint_o _ hc2)]
  have hconst2 : ∫ _a in (0 : ℝ)..(1 / 2), (2 : ℝ) = 1 := by norm_num
  rw [hconst2]
  unfold avgSlope
  linarith

/-! ### `thm:slope-consequences`(c): Average rank over uniform centres -/

/-- `thm:slope-consequences`(c), explicit constant over `Ω = [0, 1/2]²`. -/
theorem average_eRank_omega_explicit {ρ : ℝ} (hρ : 1 ≤ ρ) (F : Type*) [Field F] :
    |⨍ p in Omega, rankFun F ρ p ∂volume - avgSlope * ρ| ≤ 13216 * ρ ^ ((2 : ℝ) / 3) := by
  have hint_rank : IntegrableOn (rankFun F ρ) Omega volume :=
    integrableOn_rankFun_of_ge_one F hρ volume_omega_lt_top
  have hint_slope : IntegrableOn (fun p : ℝ × ℝ => slope p.1 p.2 * ρ) Omega volume :=
    (continuous_slope.mul continuous_const).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  have havg_slope : ⨍ p in Omega, (slope p.1 p.2 * ρ) ∂volume = avgSlope * ρ := by
    rw [setAverage_eq, integral_mul_const, ← smul_mul_assoc, ← setAverage_eq, average_slope_omega]
  rw [← havg_slope, setAverage_eq, setAverage_eq, volume_omega_real]
  simp only [smul_eq_mul, one_div, inv_inv]
  rw [← mul_sub, ← integral_sub hint_rank hint_slope, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  calc 4 * |∫ p in Omega, (rankFun F ρ p - slope p.1 p.2 * ρ) ∂volume|
      ≤ 4 * ∫ p in Omega, |rankFun F ρ p - slope p.1 p.2 * ρ| ∂volume := by
        gcongr
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun p : ℝ × ℝ => rankFun F ρ p - slope p.1 p.2 * ρ)
    _ ≤ 4 * ∫ _p in Omega, (13216 * ρ ^ ((2 : ℝ) / 3)) ∂volume := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have hint_abs : IntegrableOn (fun p : ℝ × ℝ => |rankFun F ρ p - slope p.1 p.2 * ρ|)
            Omega volume := by
          show Integrable _ (volume.restrict Omega)
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hint_rank.sub hint_slope).norm
        refine setIntegral_mono_on hint_abs
          (integrableOn_const (C := 13216 * ρ ^ ((2 : ℝ) / 3)) (hs := volume_omega_lt_top.ne))
          (measurableSet_Icc.prod measurableSet_Icc) fun p hp => ?_
        exact uniform_slope_explicit hρ hp.1 hp.2 F
    _ = 13216 * ρ ^ ((2 : ℝ) / 3) := by
        rw [setIntegral_const, smul_eq_mul, volume_omega_real]
        ring

/-- `thm:slope-consequences`(c): average rank over uniform centres in `Ω = [0, 1/2]²`. -/
theorem average_eRank_omega.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : ℝ), 1 ≤ ρ → ∀ (F : Type u) [Field F],
        |⨍ p in Omega, (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ) ∂volume -
          (4 - (4 / 3 : ℝ) * (Real.sqrt 2 + Real.log (1 + Real.sqrt 2))) * ρ| ≤
          C * ρ ^ ((2 : ℝ) / 3) :=
  ⟨13216, by norm_num, fun _ hρ F _ => average_eRank_omega_explicit hρ F⟩

/-- `thm:slope-consequences`(c): average rank over uniform centres in `[0, 1)²`
(equivalent to `Ω = [0, 1/2]²`). -/
theorem average_eRank_unitSquare.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ : ℝ), 1 ≤ ρ → ∀ (F : Type u) [Field F],
        |⨍ p in unitSquare, (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ) ∂volume -
          (4 - (4 / 3 : ℝ) * (Real.sqrt 2 + Real.log (1 + Real.sqrt 2))) * ρ| ≤
          C * ρ ^ ((2 : ℝ) / 3) := by
  refine ⟨13216, by norm_num, fun ρ hρ F _ => ?_⟩
  change |⨍ p in unitSquare, rankFun F ρ p ∂volume - avgSlope * ρ| ≤ _
  rw [← average_rankFun_omega_eq_unitSquare F hρ]
  exact average_eRank_omega_explicit hρ F

/-! ### Certified numerical value `avgSlope ≈ 0.9392171341` -/

/-- Elementary series bounds for `ln((1 + t) / (1 - t))` on `[0, 1)`:
`∑_{k < N} 2 t^(2k+1) / (2k+1) ≤ ln((1+t)/(1-t)) ≤ ∑_{k < N} 2 t^(2k+1) / (2k+1) + 2 t^(2N+1) / ((2N+1)(1 - t²))`. -/
private lemma log_one_add_div_one_sub_bounds (N : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∑ k ∈ Finset.range N, 2 * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) ≤
      Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      (∑ k ∈ Finset.range N, 2 * t ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
        2 * t ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) := by
  let S : ℝ → ℝ := fun s => ∑ k ∈ Finset.range N, 2 * s ^ (2 * k + 1) / (2 * (k : ℝ) + 1)
  let g : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - S s
  have hg_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt g (2 * s ^ (2 * N) / (1 - s ^ 2)) s := by
    intro s hs
    have hs1 : s < 1 := lt_of_le_of_lt hs.2 ht1
    have h1p : 0 < 1 + s := by linarith [hs.1]
    have h1m : 0 < 1 - s := by linarith
    have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs.1]
    have hd_log : HasDerivAt (fun u : ℝ => Real.log ((1 + u) / (1 - u))) (2 / (1 - s ^ 2)) s := by
      have hnum : HasDerivAt (fun u : ℝ => 1 + u) 1 s := by simpa using (hasDerivAt_id s).const_add 1
      have hden : HasDerivAt (fun u : ℝ => 1 - u) (-1) s := by simpa using (hasDerivAt_id s).const_sub 1
      have hdiv := hnum.fun_div hden h1m.ne'
      have hq_pos : 0 < (1 + s) / (1 - s) := div_pos h1p h1m
      refine (hdiv.log hq_pos.ne').congr_deriv ?_
      field_simp [h1p.ne', h1m.ne', h1s2.ne']
      ring
    have hd_S : HasDerivAt S (∑ k ∈ Finset.range N, 2 * s ^ (2 * k)) s := by
      have hterm : ∀ k ∈ Finset.range N,
          HasDerivAt (fun u : ℝ => 2 * u ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) (2 * s ^ (2 * k)) s := by
        intro k _
        have hpos : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
        have hp := ((hasDerivAt_pow (2 * k + 1) s).const_mul 2).div_const (2 * (k : ℝ) + 1)
        refine hp.congr_deriv ?_
        push_cast
        field_simp [hpos]
      simpa using HasDerivAt.fun_sum hterm
    refine (hd_log.sub hd_S).congr_deriv ?_
    have hgeom : (∑ k ∈ Finset.range N, 2 * s ^ (2 * k)) * (1 - s ^ 2) = 2 * (1 - s ^ (2 * N)) := by
      have h1 : ∑ k ∈ Finset.range N, 2 * s ^ (2 * k) = 2 * ∑ k ∈ Finset.range N, (s ^ 2) ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => by rw [← pow_mul]
      have h2 := geom_sum_mul (s ^ 2) N
      rw [h1]
      have hpow : (s ^ 2) ^ N = s ^ (2 * N) := by rw [← pow_mul]
      rw [hpow] at h2
      nlinarith [h2]
    field_simp [h1s2.ne']
    linarith [hgeom]
  have hg0 : g 0 = 0 := by
    simp [g, S]
  have h1t2 : 0 < 1 - t ^ 2 := by nlinarith
  constructor
  · have hmono : MonotoneOn g (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s hs => (hg_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hg_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' : s ∈ Set.Icc 0 t := interior_subset hs
        rw [(hg_deriv s hs').deriv]
        have hs0 : 0 ≤ s := hs'.1
        have h1s2 : 0 < 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
        positivity
    have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [hg0] at this
    dsimp only [g] at this
    linarith
  · let h : ℝ → ℝ := fun s => 2 * s ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)) - g s
    have hh_deriv : ∀ s ∈ Set.Icc (0 : ℝ) t,
        HasDerivAt h (2 * s ^ (2 * N) / (1 - t ^ 2) - 2 * s ^ (2 * N) / (1 - s ^ 2)) s := by
      intro s hs
      have hp := ((hasDerivAt_pow (2 * N + 1) s).const_mul 2).div_const
        ((2 * (N : ℝ) + 1) * (1 - t ^ 2))
      have hp' : HasDerivAt (fun u : ℝ => 2 * u ^ (2 * N + 1) / ((2 * (N : ℝ) + 1) * (1 - t ^ 2)))
          (2 * s ^ (2 * N) / (1 - t ^ 2)) s := by
        refine hp.congr_deriv ?_
        have hpos : (2 * (N : ℝ) + 1) ≠ 0 := by positivity
        push_cast
        field_simp [hpos, h1t2.ne']
      exact hp'.sub (hg_deriv s hs)
    have hmono : MonotoneOn h (Set.Icc 0 t) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 t) ?_ ?_ ?_
      · exact fun s hs => (hh_deriv s hs).continuousAt.continuousWithinAt
      · exact fun s hs => (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hs' : s ∈ Set.Icc 0 t := interior_subset hs
        rw [(hh_deriv s hs').deriv]
        have hs0 : 0 ≤ s := hs'.1
        have hden : 1 - t ^ 2 ≤ 1 - s ^ 2 := by nlinarith [hs'.1, hs'.2]
        have hle := div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * s ^ (2 * N)) h1t2 hden
        linarith
    have hh0 : h 0 = 0 := by simp [h, hg0]
    have := hmono ⟨le_rfl, ht0⟩ ⟨ht0, le_rfl⟩ ht0
    rw [hh0] at this
    dsimp only [h, g] at this
    linarith

/-- Certified numerical bound for the average-rank coefficient printed in `thm:slope-consequences`(c):
`|4 - (4/3)(√2 + ln(1 + √2)) - 0.9392171341| < 5e-11`. -/
theorem avgSlope_approx :
    |avgSlope - (9392171341 / 10000000000 : ℝ)| < 5 / 100000000000 := by
  -- 1. Certify √2 to 12 decimal places
  have hsq2_lo : (1414213562373 / 1000000000000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213562373 / 1000000000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq2_hi : Real.sqrt 2 < (1414213562374 / 1000000000000 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414213562374 / 1000000000000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  -- 2. Certify ln(4/3) via t = 1/7 with N = 8
  have hlog43 := log_one_add_div_one_sub_bounds 8 (t := (1 / 7 : ℝ)) (by norm_num) (by norm_num)
  have h43_eq : (1 + (1 / 7 : ℝ)) / (1 - (1 / 7 : ℝ)) = 4 / 3 := by norm_num
  rw [h43_eq] at hlog43
  have hlog43_lo : (287682072451 / 1000000000000 : ℝ) < Real.log (4 / 3) := by
    have hsum : (287682072451 / 1000000000000 : ℝ) <
        ∑ k ∈ Finset.range 8, 2 * (1 / 7 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    linarith [hlog43.1]
  have hlog43_hi : Real.log (4 / 3) < (287682072452 / 1000000000000 : ℝ) := by
    have hsum : (∑ k ∈ Finset.range 8, 2 * (1 / 7 : ℝ) ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
        2 * (1 / 7 : ℝ) ^ (2 * 8 + 1) / ((2 * (8 : ℝ) + 1) * (1 - (1 / 7 : ℝ) ^ 2)) <
        (287682072452 / 1000000000000 : ℝ) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    linarith [hlog43.2]
  -- 3. Certify ln(1 + √2) via q_lo < 1 + √2 < q_hi and q = (4/3)^3 * (27q / 64)
  set q_lo : ℝ := 2414213562373 / 1000000000000
  set q_hi : ℝ := 2414213562374 / 1000000000000
  have hlog_lo : Real.log q_lo < Real.log (1 + Real.sqrt 2) :=
    Real.log_lt_log (by dsimp only [q_lo]; norm_num) (by dsimp only [q_lo]; linarith)
  have hlog_hi : Real.log (1 + Real.sqrt 2) < Real.log q_hi :=
    Real.log_lt_log (by positivity) (by dsimp only [q_hi]; linarith)
  set t_lo : ℝ := (27 * q_lo - 64) / (27 * q_lo + 64)
  have hq_lo_split : Real.log q_lo = 3 * Real.log (4 / 3) + Real.log ((1 + t_lo) / (1 - t_lo)) := by
    have hr : q_lo = (4 / 3 : ℝ) ^ 3 * ((1 + t_lo) / (1 - t_lo)) := by
      dsimp only [t_lo, q_lo]; norm_num
    conv_lhs => rw [hr]
    rw [Real.log_mul (by norm_num) (by dsimp only [t_lo, q_lo]; norm_num), Real.log_pow]
    norm_num
  have ht_lo_bd := log_one_add_div_one_sub_bounds 4 (t := t_lo)
    (by dsimp only [t_lo, q_lo]; norm_num) (by dsimp only [t_lo, q_lo]; norm_num)
  have hlog_tlo_lo : (18327369663 / 1000000000000 : ℝ) < Real.log ((1 + t_lo) / (1 - t_lo)) := by
    have hsum : (18327369663 / 1000000000000 : ℝ) <
        ∑ k ∈ Finset.range 4, 2 * t_lo ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
      dsimp only [t_lo, q_lo]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    linarith [ht_lo_bd.1]
  set t_hi : ℝ := (27 * q_hi - 64) / (27 * q_hi + 64)
  have hq_hi_split : Real.log q_hi = 3 * Real.log (4 / 3) + Real.log ((1 + t_hi) / (1 - t_hi)) := by
    have hr : q_hi = (4 / 3 : ℝ) ^ 3 * ((1 + t_hi) / (1 - t_hi)) := by
      dsimp only [t_hi, q_hi]; norm_num
    conv_lhs => rw [hr]
    rw [Real.log_mul (by norm_num) (by dsimp only [t_hi, q_hi]; norm_num), Real.log_pow]
    norm_num
  have ht_hi_bd := log_one_add_div_one_sub_bounds 4 (t := t_hi)
    (by dsimp only [t_hi, q_hi]; norm_num) (by dsimp only [t_hi, q_hi]; norm_num)
  have hlog_thi_hi : Real.log ((1 + t_hi) / (1 - t_hi)) < (18327369666 / 1000000000000 : ℝ) := by
    have hsum : (∑ k ∈ Finset.range 4, 2 * t_hi ^ (2 * k + 1) / (2 * (k : ℝ) + 1)) +
        2 * t_hi ^ (2 * 4 + 1) / ((2 * (4 : ℝ) + 1) * (1 - t_hi ^ 2)) <
        (18327369666 / 1000000000000 : ℝ) := by
      dsimp only [t_hi, q_hi]
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num
    linarith [ht_hi_bd.2]
  have hlog_final_lo : (881373587016 / 1000000000000 : ℝ) < Real.log (1 + Real.sqrt 2) := by
    linarith only [hlog_lo, hq_lo_split, hlog43_lo, hlog_tlo_lo]
  have hlog_final_hi : Real.log (1 + Real.sqrt 2) < (881373587022 / 1000000000000 : ℝ) := by
    calc Real.log (1 + Real.sqrt 2)
        < Real.log q_hi := hlog_hi
      _ = 3 * Real.log (4 / 3) + Real.log ((1 + t_hi) / (1 - t_hi)) := hq_hi_split
      _ < 3 * (287682072452 / 1000000000000 : ℝ) + (18327369666 / 1000000000000 : ℝ) := by
          gcongr
      _ = 881373587022 / 1000000000000 := by norm_num
  unfold avgSlope
  rw [abs_lt]
  constructor <;> linarith only [hsq2_lo, hsq2_hi, hlog_final_lo, hlog_final_hi]

end LatticeDisk.Slope
