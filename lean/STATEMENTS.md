# Statements of the paper and the Lean theorems that prove them

All Lean names are in the namespace `LatticeDisk`; within a row, a prefix such as `Maximisers.` also applies to the names after it. The two lemmas of Appendix A are steps in the written proof of the theorem proved there; the corresponding Lean lemmas are in `LatticeDisk/Claims/MinCells/`.

| Section | Statement | Lean |
|---|---|---|
| 1 | Reduction of every centre to $[0,1/2]^2$ (rank) | `exists_reduced_centre` |
| 2 | Lemma 2.1 (`lem:triangular`) | `eRank_disk`, `ncard_nonemptyRows`, `exists_unitriangular_minor` |
| 2 | Example ($D_5(0,0)$ has rank 4) | `eRank_disk_five_origin`, `support_five_origin_row_lengths` |
| 2 | Proposition 2.3 (`prop:uniform`) | `eRank_disk_origin`, `eRank_disk_quarter`, `eRank_disk_half` |
| 2 | Table 1 (`tab:headline`) | `tab_headline_ranks`, `tab_headline_ratios` |
| 2 | Remark 2.4 (`rem:boundary-equiv`) | `ncard_boundaryPixels_eRank`, `finrank_ker_boxDiskOrigin`, `tendsto_nullity_fraction` (the OEIS matches are citations) |
| 2 | Proposition 2.5 (`prop:zero-half`) | `eRank_disk_zero_half`, `eRank_disk_zero_half_round` |
| 2 | Remark 2.6 (`rem:kulpa`) (the arithmetic; Kulpa's own count is a citation) | `kulpa_diag_steps_div_four` |
| 2 | Proposition 2.7 (`prop:real-radius`) | `disk_origin_eq_sqrt_floor`, `eRank_disk_origin_real`, `disk_quarter_eq_zero_of_lt`, `eRank_disk_quarter_real` |
| 2 | Observation 2.8 (`obs:noninteger`) (grid search) | `noninteger_grid` |
| 2 | Theorem 2.9 (`thm:max`) | `isGreatest_eRank_disk` |
| 2 | Theorem 2.10 (`thm:min`) | `isLeast_eRank_disk`, `isLeast_eRank_disk_round` |
| 2 | 1,429 changed entries at $R=1000$ | `changed_entries_1000` |
| 2 | Remark 2.11 (`rem:additive-id`) | `eRank_disk_additive_identity` with Theorem 2.9 (`thm:max`) and Theorem 2.10 (`thm:min`) |
| 2 | Proposition 2.12 (`prop:faces`) | `special_centres_in_openCellR2`, `openOneFace_same_disk_and_rank`, `boundary_rank_lt_max_of_ge_three`, `boundary_attains_max_iff_origin_of_le_two` |
| 2, A | Theorem 2.13 (`thm:min-cells`) | `minimising_cell_touches_boundary` |
| 3 | Theorem 3.1 (`thm:slope`) | `Slope.uniform_slope` (explicit constant 13216 in `uniform_slope_explicit`) |
| 3 | Theorem 3.2 (`thm:slope-consequences`) | `Slope.slope_consequences_a`, `slope_consequences_b`, `slope_consequences_c` |
| 3 | Equation (1) (`eq:diophantine-lb`), Equation (2) (`eq:diag-quad`) | `Maximisers.diophantine_lb_theta`, `diophantine_lb_one_sub_theta`, `diag_quad` |
| 3 | Lemma 3.3 (`lem:deficit`) | `Maximisers.deficit_identity`, `mem_maxSet_iff_deficit`, `colHeight_sum_le_iff_diag_out` |
| 3 | Lemma 3.4 (`lem:diag-drop`) | `Maximisers.diag_drop_bound` |
| 3 | Theorem 3.5 (`thm:max-outer`) | `Maximisers.max_outer_a`, `max_outer_b`, `max_outer_c`, `WPlus_lt_deltaPlus`, `WMinus_lt_nine_sqrt_deltaMinus` |
| 3 | Theorem 3.6 (`thm:max-inner`) | `Maximisers.max_inner` |
| 3 | Corollary 3.7 (`cor:max-scaling`) | `Maximisers.max_scaling`, with the four Pell equations tied to $\Delta_\pm$ by `deltaPlus_eq_one_iff`, `deltaPlus_eq_four_iff`, `deltaMinus_eq_four_iff`, `deltaMinus_eq_seven_iff` |
| 4 | Theorem 4.1 (`thm:term-rank`) | `termRank_disk`, `termRank_disk_zero`, `exists_isUnit_filling_disk_iff`, `generic_isUnit_disk_iff` |
| 4 | Proposition 4.2 (`prop:sym-psd`) | `generic_symmetric`, `not_posSemidef` |
| 4 | Proposition 4.3 (`prop:parity`) | `termRank_canvas_odd`, `termRank_canvas_even`, `canvas_singular`, `parity_centred`, `parity_half` |
| 4 | Theorem 4.4 (`thm:outlines`) | `centred_outlines`, `outlines_le` |
| 4 | Proposition 4.5 (`prop:outline-indicator`) | `outline_eRank_field_independent`, `eRank_centred_inner4` |
| 4 | Theorem 4.6 (`thm:annulus-threshold`) | `termRank_annulus_of_lt`, `termRank_annulus_lt`, `le_thresholdSq`, `thresholdSq_le_half`, `abs_threshold_sub_le`, `lt_threshold_of_lt`, `annulus_box` |
| 4 | Lemma 4.7 (`lem:interval-hall`) | `interval_hall` |
| 4 | Theorem 4.8 (`thm:annulus-high`) | `annulus_high`, `annulus_high_int` |
| 4 | Corollary 4.9 (`cor:annulus-uniform`) | `annulus_uniform`, `mu_annulus_low`, `mu_annulus_high`, `unitAnnulus_bounds` |
| 4 | Proposition 4.10 (`prop:filling-invariants`) | `filling_invariants`, `filling_ranks`, `filling_signs`, `filling_generic`, `filling_two` |
| 4 | Proposition 4.11 (`prop:elimination`) | `noFill_iff`, `exists_validStep`, `elimination_LU`, `outsideIn_step`, `outsideIn_updates`, `outsideIn_generic`, `existsUnique_outsideIn`, `disk_update_count`, `dense_update_count` |
| 1, 4 | Term-rank symmetry; opening of Section 4; $R=8.5$ annulus example | `exists_reduced_centre_termRank`, `exists_isUnit_filling_iff`, `generic_isUnit_iff`, `annulus_example` |
| 4 | Max-plus rank paragraph | `isLeast_maxPlusFactor`, `ncard_chord_lengths`; its last sentence is `maxPlus_chord_extremal` |
| 5 | Theorem 5.1 (`thm:ferrers-duality`) | verified, except the $O(N+M)$ time remark in (a): `Ferrers.strong_duality`, `greedy_attains`, `rank_le_kappa`, `greedy_minor_det_ne_zero`, `generic_rank`. This formalisation does not model running time; what is proved is that one pass over the $N$ rows computes the greedy sequence |
| 5 | Equation (4) (`eq:surplus-id`) | `Ferrers.surplus_identity` |
| 5 | Proposition 5.2 (`prop:zero-surplus`) | `Ferrers.zero_surplus` |
| 5 | Equation (5) (`eq:folded-gaps`) | `Radial.folded_gaps` |
| 5 | Theorem 5.3 (`thm:disk-reduction`) | `Radial.disk_reduction_int`, `disk_reduction_generic`, `real_radius_counterexample`, `counterexample_generic_rat`, `disk_reduction_real` |
| 5 | Theorem 5.4 (`thm:radial-centres`) | `Radial.uniform_generic`, the five `uncapped_*` criteria, `radialSlope_values`, `B_bounds`, `delta_asymptotic`, `slope_lt_radialSlope_iff`, `uniform_centres_tfae`, `generic_rank_slope`. The criteria are proved for the centres the paper lists, not separately for their transposes |
| 5 | Theorem 5.5 (`thm:radial-nongeneric`) | `Radial.qualifying_iff`, `qualifying_list`, `qualifying_density`, `linear_counterexample`, `linear_counterexample_generic`, `quadratic_counterexample`, `packing_isSWShape`, `block_decomposition`, `det_hessenberg`, `rank_linear`, `rank_linear_pos`, `eRank_radial_linear_eq` |
| 5 | Proposition 5.6 (`prop:cube-witness`) | `Radial.cube_witness` |
| Open problems | At $R=5$ the closure of a maximising cell contains $(0,0)$ | `maximising_cell_touches_origin` |
| Open problems | Lemma 2.1 (`lem:triangular`) for ellipses and $\ell_p$ disks; ellipse with semi-axes 3 and 8 | `corner_count_shape`, `isQuarterShape_ellipse`, `isQuarterShape_lpDisk`, `ellipse_three_eight` |
| 1 | The box $[-R,R]^2$ | `support_subset_box` |
| 1 | Rank is the least number of separable filters | `isLeast_separable` |
| 1 | $\mathrm{GF}(3)$ filling counts 4096 and 5248; equal anti-diagonal sizes | `ncard_fillings_rank_four`, `ncard_fillings_total`, `antidiagonal_sizes` |
| 1, 2 | Leading term $(2-\sqrt2)R$; only $O_\delta(R)$ points change under a shift | `leading_term`, `changed_subset_nearCircle`, `changed_entries_isBigO` |
| 3 | Caption of the rank-map figure: extremes 24 and 47, difference below 7 | `rank_map` |
| 4 | Max-plus rank and chord counts at the extremal centres | `maxPlus_chord_extremal` |
| 5 | $\lambda=(10^5,5^5)$ has $B+1=7$, $\kappa_2=4$ | `Ferrers.tenFive_example` |
