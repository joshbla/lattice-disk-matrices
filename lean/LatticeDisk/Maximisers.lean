import LatticeDisk.Maximisers.Def
import LatticeDisk.Maximisers.Deficit
import LatticeDisk.Maximisers.Outer
import LatticeDisk.Maximisers.Inner
import LatticeDisk.Maximisers.Weyl
import LatticeDisk.Maximisers.Scaling

/-!
# Exact geometry of the maximising set (`sec:maximisers`)

Main theorems from Subsection 3.3 of `paper/main.tex`:
- `eq:diophantine-lb`: `diophantine_lb_theta`, `diophantine_lb_one_sub_theta`.
- `eq:diag-quad`: `diag_quad`.
- `lem:deficit`: `deficit_identity`, `mem_maxSet_iff_deficit`, `colHeight_sum_le_iff_diag_out`.
- `lem:diag-drop`: `diag_drop_bound`.
- `thm:max-outer`: `max_outer_a`, `max_outer_b`, `WPlus_lt_deltaPlus`,
  `WMinus_lt_nine_sqrt_deltaMinus`, `max_outer_c`.
- `thm:max-inner`: `innerRect_subset_maxSet`, `max_inner_bounds`.
- Weyl equidistribution (for any irrational `α`): `Weyl.weyl_tendsto_continuousOn_Icc`,
  `Weyl.weyl_density_Icc`, `Weyl.weyl_density_Ioo`, `Weyl.weyl_density_Ico`,
  `Weyl.weyl_density_Ioc`.
- `cor:max-scaling`: `max_scaling_a`, `max_scaling_b`, `max_scaling_c_universal`,
  `pell_family_deltaPlus_one`, `pell_family_deltaPlus_four`, `pell_family_deltaMinus_four`,
  `pell_family_deltaMinus_seven`, `deltaPlus_eq_one_iff`, `deltaPlus_eq_four_iff`,
  `deltaMinus_eq_four_iff`, `deltaMinus_eq_seven_iff`, `area_le_pell_bound`,
  `max_scaling_c_liminf`, `max_scaling_d_density`, `max_scaling_d_no_density_one`,
  `max_scaling_d_cesaro`, and the combined field-quantified `max_inner`, `max_scaling`.
-/

namespace LatticeDisk.Maximisers

open LatticeDisk MeasureTheory Filter Topology

/-- Combined statement of `thm:max-outer` (parts (a), (b), (c)). -/
theorem max_outer.{u} {R : ℕ} (hR : 1 ≤ R) (F : Type u) [Field F] :
    (∀ a b : ℝ, (a, b) ∈ Omega →
      (disk F (R : ℝ) a b).eRank = ((4 * R - m R : ℕ) : ℕ∞) →
      |a - 1 / 4| + |b - 1 / 4| < 3 / Real.sqrt (R : ℝ) ∧
      euclidDist (a, b) (1 / 4, 1 / 4) < 3 / Real.sqrt (R : ℝ) ∧
      WPlus R a b < 3 * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) ∧
      WMinus R a b < 8 * Real.sqrt (theta R / (R : ℝ))) ∧
    euclidDiam (maxSet R) < 6 / Real.sqrt (R : ℝ) ∧
    (volume : Measure (ℝ × ℝ)).real (maxSet R) ≤
      48 * Real.sqrt (theta R / (R : ℝ)) * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) := by
  refine ⟨fun a b hab hr => ?_, (max_outer_a hR).2, max_outer_c hR⟩
  have hmem : (a, b) ∈ maxSet R := (mem_maxSet_iff_eRank F R (a, b)).2 ⟨hab, hr⟩
  have ha := (max_outer_a hR).1 a b hmem
  have hb := max_outer_b hR hmem
  exact ⟨ha.1, ha.2, hb.1, hb.2⟩

/-- Combined statement of `thm:max-inner` over any field `F`. -/
theorem max_inner.{u} {R : ℕ} (hR : 1 ≤ R) (F : Type u) [Field F] :
    let M : Set (ℝ × ℝ) :=
      {p ∈ Omega | (disk F (R : ℝ) p.1 p.2).eRank = ((4 * R - m R : ℕ) : ℕ∞)}
    innerRect R ⊆ M ∩ (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) ∧
    (volume : Measure (ℝ × ℝ)).real M ≥ (volume : Measure (ℝ × ℝ)).real (innerRect R) ∧
    (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) <
      (volume : Measure (ℝ × ℝ)).real (innerRect R) ∧
    euclidDiam M ≥ euclidDiam (innerRect R) ∧
    (8 / 100 : ℝ) / Real.sqrt (R : ℝ) < euclidDiam (innerRect R) := by
  have hM : {p ∈ Omega | (disk F (R : ℝ) p.1 p.2).eRank = ((4 * R - m R : ℕ) : ℕ∞)} = maxSet R :=
    Set.ext fun p => (mem_maxSet_iff_eRank F R p).symm
  dsimp only
  rw [hM]
  have hi := max_inner_bounds hR
  exact ⟨innerRect_subset_maxSet hR, hi.1, hi.2.1, hi.2.2.1, hi.2.2.2⟩

/-- Combined statement of `cor:max-scaling` (parts (a)–(d)) over any field `F`. -/
theorem max_scaling.{u} (F : Type u) [Field F] :
    let M : ℕ → Set (ℝ × ℝ) := fun R =>
      {p ∈ Omega | (disk F (R : ℝ) p.1 p.2).eRank = ((4 * R - m R : ℕ) : ℕ∞)}
    -- (a) Diameter scaling for every `R ≥ 1`
    (∀ R : ℕ, 1 ≤ R →
      (8 / 100 : ℝ) / Real.sqrt (R : ℝ) < euclidDiam (M R) ∧
      euclidDiam (M R) < 6 / Real.sqrt (R : ℝ)) ∧
    -- (b) Exact area scaling in terms of `θ_R` for every `R ≥ 1`
    (∀ R : ℕ, 1 ≤ R →
      (16 / 1000 : ℝ) * Real.sqrt (theta R / (R : ℝ)) *
        min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R) < (volume : Measure (ℝ × ℝ)).real (M R) ∧
      (volume : Measure (ℝ × ℝ)).real (M R) ≤
        48 * Real.sqrt (theta R / (R : ℝ)) * min ((R : ℝ) ^ (-(1 : ℝ) / 2)) (1 - theta R)) ∧
    -- (c) Universal bounds, four infinite Pell families, `Θ(R^(-3/2))` along them, and `liminf`s
    (∀ R : ℕ, 1 ≤ R →
      (169 / 100000 : ℝ) * (R : ℝ) ^ (-(3 : ℝ) / 2) < (volume : Measure (ℝ × ℝ)).real (M R) ∧
      (volume : Measure (ℝ × ℝ)).real (M R) ≤ 48 * (R : ℝ) ^ (-(1 : ℝ))) ∧
    (Set.Infinite {R : ℕ | 1 ≤ R ∧ deltaPlus R = 1} ∧
      Set.Infinite {R : ℕ | 1 ≤ R ∧ deltaPlus R = 4} ∧
      Set.Infinite {R : ℕ | 1 ≤ R ∧ deltaMinus R = 4} ∧
      Set.Infinite {R : ℕ | 2 ≤ R ∧ deltaMinus R = 7}) ∧
    (∀ R : ℕ, 1 ≤ R → (deltaPlus R ≤ 4 ∨ deltaMinus R ≤ 7) →
      (volume : Measure (ℝ × ℝ)).real (M R) ≤ 64 * (R : ℝ) ^ (-(3 : ℝ) / 2)) ∧
    (Filter.liminf (fun R : ℕ => (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (M R)) atTop = 0 ∧
      0 < Filter.liminf (fun R : ℕ => (R : ℝ) ^ ((3 : ℝ) / 2) *
        (volume : Measure (ℝ × ℝ)).real (M R)) atTop ∧
      Filter.liminf (fun R : ℕ => (R : ℝ) ^ ((3 : ℝ) / 2) *
        (volume : Measure (ℝ × ℝ)).real (M R)) atTop ≤ 64) ∧
    -- (d) Density `1 - 2ε` with `Θ_ε(1/R)`, no density-1 constant, and Cesàro bounds
    (∀ ε : ℝ, 0 < ε → ε < 1 / 2 →
      Tendsto
        (fun N : ℕ =>
          (((Finset.Icc 1 N).filter (fun R => theta R ∈ Set.Icc ε (1 - ε))).card : ℝ) / (N : ℝ))
        atTop (nhds (1 - 2 * ε)) ∧
      ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
        ∀ R : ℕ, 1 ≤ R → theta R ∈ Set.Icc ε (1 - ε) →
          c₁ / (R : ℝ) ≤ (volume : Measure (ℝ × ℝ)).real (M R) ∧
          (volume : Measure (ℝ × ℝ)).real (M R) ≤ c₂ / (R : ℝ)) ∧
    (∀ c : ℝ, 0 < c → ∀ (S : Set ℕ) [DecidablePred (· ∈ S)],
      (∀ R ∈ S, 1 ≤ R → c / (R : ℝ) ≤ (volume : Measure (ℝ × ℝ)).real (M R)) →
      ¬ Tendsto (fun N : ℕ => (((Finset.Icc 1 N).filter (· ∈ S)).card : ℝ) / (N : ℝ))
          atTop (nhds 1)) ∧
    ((32 / 1000 : ℝ) / 3 ≤
        Filter.liminf (fun N : ℕ =>
          (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (M R))
          atTop ∧
      Filter.liminf (fun N : ℕ =>
          (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (M R))
          atTop ≤
        Filter.limsup (fun N : ℕ =>
          (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (M R))
          atTop ∧
      Filter.limsup (fun N : ℕ =>
          (1 / (N : ℝ)) * ∑ R ∈ Finset.Icc 1 N, (R : ℝ) * (volume : Measure (ℝ × ℝ)).real (M R))
          atTop ≤ 32) := by
  have hM : ∀ R : ℕ,
      {p ∈ Omega | (disk F (R : ℝ) p.1 p.2).eRank = ((4 * R - m R : ℕ) : ℕ∞)} = maxSet R :=
    fun R => Set.ext fun p => (mem_maxSet_iff_eRank F R p).symm
  dsimp only
  simp_rw [hM]
  refine ⟨fun _ hR => max_scaling_a hR, fun _ hR => max_scaling_b hR,
    fun _ hR => max_scaling_c_universal hR,
    ⟨pell_family_deltaPlus_one, pell_family_deltaPlus_four,
     pell_family_deltaMinus_four, pell_family_deltaMinus_seven⟩,
    fun _ hR h => area_le_pell_bound hR h,
    ⟨max_scaling_c_liminf.1, lt_of_lt_of_le (by norm_num) max_scaling_c_liminf.2.1,
     max_scaling_c_liminf.2.2⟩,
    fun _ hε0 hε1 => max_scaling_d_density hε0 hε1,
    fun _ hc _ _ hS => max_scaling_d_no_density_one hc hS,
    max_scaling_d_cesaro⟩

end LatticeDisk.Maximisers
