import LatticeDisk.Claims.Evaluate
import LatticeDisk.Extremes.Faces

/-!
# At `R = 5` a maximising cell has the origin in its closure (`prob:max-set`)

The segment `{(3t, 4t) : 0 < t ≤ 1/100}` meets no circle of the arrangement, so it lies in one open
cell. The rank there is `6`, the maximum, while the rank at `(0, 0)` is `4`.
-/

namespace LatticeDisk

/-- The segment avoids every circle of radius `5` about a lattice point. -/
lemma segment_notMem_circleUnion {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 100) :
    (3 * t, 4 * t) ∉ circleUnion 5 := by
  intro h
  obtain ⟨⟨i, j⟩, hp⟩ := Set.mem_iUnion.1 h
  have hp : ((i : ℝ) - 3 * t) ^ 2 + ((j : ℝ) - 4 * t) ^ 2 = ((5 : ℕ) : ℝ) ^ 2 := hp
  push_cast at hp
  have hi := abs_le.1 (abs_le_of_sq_le_sq (a := (i : ℝ) - 3 * t) (b := 5)
    (by nlinarith [sq_nonneg ((j : ℝ) - 4 * t)]) (by norm_num))
  have hj := abs_le.1 (abs_le_of_sq_le_sq (a := (j : ℝ) - 4 * t) (b := 5)
    (by nlinarith [sq_nonneg ((i : ℝ) - 3 * t)]) (by norm_num))
  have e : ((i ^ 2 + j ^ 2 - 25 : ℤ) : ℝ) = t * (6 * i + 8 * j) - 25 * t ^ 2 := by
    push_cast; linarith
  have h2 : i ^ 2 + j ^ 2 - 25 = 0 := by
    have h3 : (-1 : ℝ) < ((i ^ 2 + j ^ 2 - 25 : ℤ) : ℝ) := by rw [e]; nlinarith
    have h4 : ((i ^ 2 + j ^ 2 - 25 : ℤ) : ℝ) < 1 := by rw [e]; nlinarith
    have h3' : -1 < i ^ 2 + j ^ 2 - 25 := by exact_mod_cast h3
    have h4' : i ^ 2 + j ^ 2 - 25 < 1 := by exact_mod_cast h4
    omega
  rw [h2] at e
  have h5 : ((6 * i + 8 * j : ℤ) : ℝ) = 25 * t := by
    have : t * ((6 * i + 8 * j : ℝ) - 25 * t) = 0 := by push_cast at e; linarith
    rcases mul_eq_zero.1 this with h | h
    · exact absurd h h0.ne'
    · push_cast; linarith
  have h6 : (0 : ℝ) < ((6 * i + 8 * j : ℤ) : ℝ) := by rw [h5]; linarith
  have h7 : ((6 * i + 8 * j : ℤ) : ℝ) < 1 := by rw [h5]; linarith
  have h6' : 0 < 6 * i + 8 * j := by exact_mod_cast h6
  have h7' : 6 * i + 8 * j < 1 := by exact_mod_cast h7
  omega

/-- `prob:max-set`: at `R = 5` some open cell on which the rank is the maximum `6` has `(0, 0)` in
its closure, and `(0, 0)` is not itself maximising. -/
theorem maximising_cell_touches_origin (K : Type*) [Field K] :
    (∃ F : Set (ℝ × ℝ), isOpenCellOmega 5 F ∧ ((0 : ℝ), (0 : ℝ)) ∈ closure F ∧
      (∀ z ∈ F, (disk K ((5 : ℕ) : ℝ) z.1 z.2).eRank = 6)) ∧
    IsGreatest (Set.range fun p : ℝ × ℝ => (disk K ((5 : ℕ) : ℝ) p.1 p.2).eRank) 6 ∧
    (disk K ((5 : ℕ) : ℝ) 0 0).eRank = 4 := by
  let γ : ℝ → ℝ × ℝ := fun t => (3 * t, 4 * t)
  have hγ : Continuous γ := by fun_prop
  have hsub : γ '' Set.Ioc 0 (1 / 100) ⊆ omegaInt \ circleUnion 5 := by
    rintro _ ⟨t, ⟨h0, h1⟩, rfl⟩
    exact ⟨⟨⟨by simp only [γ]; linarith, by simp only [γ]; linarith⟩,
      by simp only [γ]; linarith, by simp only [γ]; linarith⟩, segment_notMem_circleUnion h0 h1⟩
  have hz : γ (1 / 100) ∈ γ '' Set.Ioc 0 (1 / 100) := ⟨1 / 100, by norm_num, rfl⟩
  have hsub' := (isPreconnected_Ioc.image γ hγ.continuousOn).subset_connectedComponentIn hz hsub
  have hcell : isOpenCellOmega 5 (connectedComponentIn (omegaInt \ circleUnion 5) (γ (1 / 100))) :=
    ⟨_, hsub hz, rfl⟩
  refine ⟨⟨_, hcell, closure_mono hsub' ?_, fun z hzF => ?_⟩, ?_, ?_⟩
  · have h := image_closure_subset_closure_image (s := Set.Ioc (0 : ℝ) (1 / 100)) hγ
    refine h ⟨0, ?_, by simp [γ]⟩
    rw [closure_Ioc (by norm_num)]
    norm_num
  · have h1 := support_const_on_openCellOmega hcell z hzF _ (hsub' hz)
    have h2 : disk K ((5 : ℕ) : ℝ) z.1 z.2 = disk K ((5 : ℕ) : ℝ) (γ (1 / 100)).1 (γ (1 / 100)).2 := by
      classical
      ext i j
      simp only [disk]
      exact if_congr (by rw [h1]) rfl rfl
    have h3 := eRank_disk_eq_rankEval K (N := 250000) (Q := 100) (p := 3) (q := 4) (n := 12)
      (ρ := ((5 : ℕ) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [h2, show (γ (1 / 100)).1 = ((3 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num [γ],
      show (γ (1 / 100)).2 = ((4 : ℕ) : ℝ) / ((100 : ℕ) : ℝ) by norm_num [γ], h3]
    exact congrArg Nat.cast (show Eval.rankEval 250000 100 3 4 12 = 6 by decide +kernel)
  · have h := isGreatest_eRank_disk K (R := 5) (by norm_num)
    have h1 : ⌊Real.sqrt 8 * ((5 : ℕ) : ℝ)⌋₊ = 14 := by
      rw [Nat.floor_eq_iff (by positivity)]
      have h2 := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
      have h3 := Real.sqrt_nonneg 8
      push_cast
      constructor <;> nlinarith
    rw [h1] at h
    exact h
  · have h3 := eRank_disk_eq_rankEval K (N := 25) (Q := 1) (p := 0) (q := 0) (n := 12)
      (ρ := ((5 : ℕ) : ℝ)) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    simp only [Nat.cast_zero, zero_div] at h3
    rw [h3]
    exact congrArg Nat.cast (show Eval.rankEval 25 1 0 0 12 = 4 by decide +kernel)

end LatticeDisk
