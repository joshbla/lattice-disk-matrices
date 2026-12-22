import LatticeDisk.Slope.Def
import LatticeDisk.Slope.ClassCount
import LatticeDisk.Slope.MainTerm
import LatticeDisk.Slope.Geometry
import LatticeDisk.Slope.Average

/-!
# Uniform slope theorem (`thm:slope`) and its consequences (`thm:slope-consequences`)

Main theorems from Section 3 of `paper/main.tex`:
- `thm:slope`: `uniform_slope` (and explicit-constant `uniform_slope_explicit`, plus continuity
  `continuous_slope` and special values `slope_quarter`, `slope_of_mem_omegaCorners`).
- `thm:slope-consequences`(a): `slope_le_max`, `slope_eq_max_iff`, `slope_taylor_quarter`,
  `slope_hessian_quarter`, `maximiser_localisation`.
- `thm:slope-consequences`(b): `slope_concaveOn_omega`, `slope_strictConcaveOn_edge_bottom`,
  `slope_strictConcaveOn_edge_top`, `slope_strictConcaveOn_edge_left`,
  `slope_strictConcaveOn_edge_right`, `slope_gt_min`, `slope_linear_corner_growth`,
  `near_minimiser_localisation`, `tendsto_max_div_min_eRank`,
  `tendsto_max_div_min_eRank_omega`.
- `thm:slope-consequences`(c): `measurable_rankFun`, `average_rankFun_omega_eq_unitSquare`,
  `average_slope_omega`, `average_eRank_omega`, `average_eRank_unitSquare`, `avgSlope_approx`.
-/

namespace LatticeDisk.Slope

open LatticeDisk MeasureTheory Filter Topology Asymptotics

/-- Combined statement of `thm:slope-consequences`(a) (unique maximiser, Taylor expansion,
Hessian `-8√2 I`, and `O(ρ^(-1/6))` maximiser localisation). -/
theorem slope_consequences_a.{u} :
    (∀ a b : ℝ, (a, b) ∈ Omega → slope a b ≤ 4 - Real.sqrt 8) ∧
    (∀ a b : ℝ, (a, b) ∈ Omega → (slope a b = 4 - Real.sqrt 8 ↔ (a, b) = (1 / 4, 1 / 4))) ∧
    ((fun p : ℝ × ℝ => slope (1 / 4 + p.1) (1 / 4 + p.2) -
        (4 - Real.sqrt 8 - 4 * Real.sqrt 2 * (p.1 ^ 2 + p.2 ^ 2))) =O[nhds ((0 : ℝ), (0 : ℝ))]
      (fun p : ℝ × ℝ => |p.1| ^ 3 + |p.2| ^ 3)) ∧
    (!![deriv (fun a => deriv (fun x => slope x (1 / 4)) a) (1 / 4),
        deriv (fun b => deriv (fun a => slope a b) (1 / 4)) (1 / 4);
        deriv (fun a => deriv (fun b => slope a b) (1 / 4)) (1 / 4),
        deriv (fun b => deriv (fun y => slope (1 / 4) y) b) (1 / 4)] =
      (-8 * Real.sqrt 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) ∧
    (∃ K : ℝ, 0 < K ∧
      ∀ (ρ a b : ℝ), 1 ≤ ρ → (a, b) ∈ Omega →
        ∀ (F : Type u) [Field F],
          (∀ a' b' : ℝ, (a', b') ∈ Omega → (disk F ρ a' b').eRank ≤ (disk F ρ a b).eRank) →
          euclidDist (a, b) (1 / 4, 1 / 4) ≤ K * ρ ^ (-(1 : ℝ) / 6)) :=
  ⟨fun _ _ h => slope_le_max h,
   fun _ _ h => slope_eq_max_iff h,
   slope_taylor_quarter,
   slope_hessian_quarter,
   maximiser_localisation⟩

/-- Combined statement of `thm:slope-consequences`(b) (concavity on `Ω`, strict concavity on each
edge of `∂Ω`, strict positivity away from `{0, 1/2}²`, linear growth away from corners,
`O_K(ρ^(-1/3))` near-minimiser localisation, and ratio limit `2`). -/
theorem slope_consequences_b.{u} :
    ConcaveOn ℝ Omega (fun p : ℝ × ℝ => slope p.1 p.2) ∧
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun a => slope a 0) ∧
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun a => slope a (1 / 2)) ∧
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun b => slope 0 b) ∧
    StrictConcaveOn ℝ (Set.Icc (0 : ℝ) (1 / 2)) (fun b => slope (1 / 2) b) ∧
    (∀ a b : ℝ, (a, b) ∈ Omega → (a, b) ∉ omegaCorners → 2 - Real.sqrt 2 < slope a b) ∧
    (∃ η₂ : ℝ, 0 < η₂ ∧
      ∀ a b : ℝ, (a, b) ∈ Omega → η₂ * distToCorners a b ≤ slope a b - (2 - Real.sqrt 2)) ∧
    (∀ K : ℝ, ∃ C_K : ℝ, 0 < C_K ∧
      ∀ (ρ a b : ℝ), 1 ≤ ρ → (a, b) ∈ Omega →
        ∀ (F : Type u) [Field F],
          (((disk F ρ a b).eRank.toNat : ℕ) : ℝ) ≤
            sInf ((fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) '' Omega) +
              K * ρ ^ ((2 : ℝ) / 3) →
          distToCorners a b ≤ C_K * ρ ^ (-(1 : ℝ) / 3)) ∧
    (∀ (F : Type u) [Field F],
      Tendsto (fun ρ : ℝ =>
          sSup (Set.range fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)) /
          sInf (Set.range fun p : ℝ × ℝ => (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ)))
        atTop (nhds 2)) :=
  ⟨slope_concaveOn_omega,
   slope_strictConcaveOn_edge_bottom,
   slope_strictConcaveOn_edge_top,
   slope_strictConcaveOn_edge_left,
   slope_strictConcaveOn_edge_right,
   fun _ _ h hnc => slope_gt_min h hnc,
   slope_linear_corner_growth,
   near_minimiser_localisation,
   fun F _ => tendsto_max_div_min_eRank F⟩

/-- Combined statement of `thm:slope-consequences`(c) (measurability, equivalence of uniform
averages on `Ω = [0, 1/2]²` and `[0, 1)²`, exact integral coefficient with `O(ρ^(2/3))` error,
and certified decimal value `0.9392171341`). -/
theorem slope_consequences_c.{u} :
    (∀ (F : Type u) [Field F] (ρ : ℝ), Measurable (rankFun F ρ)) ∧
    (∀ (F : Type u) [Field F] (ρ : ℝ), 1 ≤ ρ →
      ⨍ p in Omega, rankFun F ρ p ∂volume = ⨍ p in unitSquare, rankFun F ρ p ∂volume) ∧
    (∃ C : ℝ, 0 < C ∧
      ∀ (ρ : ℝ), 1 ≤ ρ → ∀ (F : Type u) [Field F],
        |⨍ p in Omega, (((disk F ρ p.1 p.2).eRank.toNat : ℕ) : ℝ) ∂volume -
          (4 - (4 / 3 : ℝ) * (Real.sqrt 2 + Real.log (1 + Real.sqrt 2))) * ρ| ≤
          C * ρ ^ ((2 : ℝ) / 3)) ∧
    (|(4 - (4 / 3 : ℝ) * (Real.sqrt 2 + Real.log (1 + Real.sqrt 2))) -
      (9392171341 / 10000000000 : ℝ)| < 5 / 100000000000) :=
  ⟨fun F _ ρ => measurable_rankFun F ρ,
   fun F _ _ hρ => average_rankFun_omega_eq_unitSquare F hρ,
   average_eRank_omega,
   avgSlope_approx⟩

end LatticeDisk.Slope
