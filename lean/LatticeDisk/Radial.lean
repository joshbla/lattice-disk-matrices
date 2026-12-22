import LatticeDisk.Radial.Defs
import LatticeDisk.Radial.OneRect
import LatticeDisk.Radial.Geometry
import LatticeDisk.Radial.Connect
import LatticeDisk.Radial.Reduction
import LatticeDisk.Radial.Example
import LatticeDisk.Radial.Uniform
import LatticeDisk.Radial.RadialSlope
import LatticeDisk.Radial.Linear
import LatticeDisk.Radial.Nongeneric
import LatticeDisk.Radial.Density

/-!
# Radial polynomial fillings of lattice disks

The disk results of the section "Radial Polynomial Fillings" of `paper/main.tex`, all in the namespace
`LatticeDisk.Radial`. `radial L φ ρ a b` is the disk matrix `A(φ)` on `ℤ × ℤ` (zero off the disk), with
rank `Matrix.eRank`; `shape ρ a b` is the reduced shape, `reduced L φ ρ a b` the reduced matrix, and
`eRank_radial` identifies the two ranks. `IsGenericRank L m ρ a b n` says that `n` is the generic rank in
degree `m` over the extension `L` of `ℚ(a, b)`. Indices start from `0`, so the paper's `x_k` is
`foldedDist a (k - 1)`.

- `eq:folded-gaps`: `folded_gaps`.
- `thm:disk-reduction`(a): `disk_reduction_int`, `disk_reduction_generic`; (b):
  `real_radius_counterexample`, `counterexample_generic`, `counterexample_generic_rat`; (c):
  `disk_reduction_real`.
- `thm:radial-centres`(a): `uniform_generic`; the bullets: `uncapped_origin`, `uncapped_half`,
  `uncapped_zero_half`, `uncapped_quarter`, `uncapped_mixed`; (b): `radialSlope_values`, `B_bounds`,
  `delta_asymptotic`, `slope_lt_radialSlope_iff`, `uniform_centres_tfae`, `generic_rank_slope`.
- `thm:radial-nongeneric`(a)(i): `qualifying_iff`, `qualifying_list`, `qualifying_density`,
  `linear_counterexample`, `linear_counterexample_generic`; (a)(ii): `quadratic_counterexample`; (b):
  `block_decomposition`, `packing_isSWShape`, `det_hessenberg`, `rank_linear`, `rank_linear_pos`,
  `eRank_radial_linear`, `eRank_radial_linear_eq`, `eRank_radial_linear_pos`.
- `prop:cube-witness`: `cube_witness`.
-/
