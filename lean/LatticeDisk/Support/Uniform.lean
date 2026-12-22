import LatticeDisk.Support.Threshold
import LatticeDisk.Support.AnnulusHigh
import LatticeDisk.Support.Outlines

/-!
# Uniform annulus profile (`cor:annulus-uniform`)
-/

namespace LatticeDisk

variable {R : ℕ}

lemma finite_shell_Iic (ρ a b : ℝ) : (shell (Set.Iic (ρ ^ 2)) a b).Finite := finite_support ρ a b

lemma finite_shell_Ioc (R r a b : ℝ) : (shell (Set.Ioc (r ^ 2) (R ^ 2)) a b).Finite :=
  finite_annulus R r a b

/-- At every centre the disk's term rank is `2R - 1` or `2R`. -/
lemma termRank_disk_bounds (hR : 1 ≤ R) (a b : ℝ) :
    2 * R - 1 ≤ termRank (support R a b) ∧ termRank (support R a b) ≤ 2 * R := by
  obtain ⟨a', b', h1, h2, h3, h4⟩ := exists_reduced_centre_termRank a b
  have := h4 _ (finite_shell_Iic (R : ℝ))
  rw [← support_eq_shell, ← support_eq_shell] at this
  rw [← this]
  exact termRank_bounds hR h1 h2 h3

/-- Below `(R - 1/2) / √2` the annulus keeps the disk's term rank, at every centre. -/
lemma termRank_annulus_eq_of_lt (hR : 1 ≤ R) (a b : ℝ) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < (R - 1 / 2) / Real.sqrt 2) :
    termRank (annulus R r a b) = termRank (support R a b) := by
  obtain ⟨a', b', h1, h2, h3, h4⟩ := exists_reduced_centre_termRank a b
  have e1 := h4 _ (finite_shell_Iic (R : ℝ))
  have e2 := h4 _ (finite_shell_Ioc (R : ℝ) r)
  rw [← support_eq_shell, ← support_eq_shell] at e1
  rw [← annulus_eq_shell, ← annulus_eq_shell] at e2
  rw [← e1, ← e2]
  exact termRank_annulus_of_lt hR h1 h2 h3 hr0 (lt_threshold_of_lt hR h1 h2 h3 hr0 hr)

/-- `cor:annulus-uniform`(a): `-18 ≤ τ(A_{R,r}(a, b)) - T ≤ 4` with
`T = min(τ_disk, 4R - 2√2 r)`. -/
theorem annulus_uniform (hR : 6 ≤ R) (a b : ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hrR : r ≤ R - 1) :
    -18 ≤ (termRank (annulus R r a b) : ℝ) -
      min (termRank (support R a b) : ℝ) (4 * R - 2 * Real.sqrt 2 * r) ∧
    (termRank (annulus R r a b) : ℝ) -
      min (termRank (support R a b) : ℝ) (4 * R - 2 * Real.sqrt 2 * r) ≤ 4 := by
  have hR' : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hdisk : (termRank (support R a b) : ℝ) ≤ 2 * R := by
    exact_mod_cast (termRank_disk_bounds (by omega) a b).2
  have hle1 : (termRank (annulus R r a b) : ℝ) ≤ termRank (support R a b) := by
    exact_mod_cast termRank_mono (finite_support _ _ _) (annulus_subset_support _ _ _ _)
  have hle2 : (termRank (annulus R r a b) : ℝ) ≤ 4 * R - 2 * Real.sqrt 2 * r + 4 :=
    le_trans (by exact_mod_cast termRank_annulus_le_highLines hr0)
      (highLines_le hr0 (by linarith) a b)
  have hT1 := min_le_left (termRank (support R a b) : ℝ) (4 * R - 2 * Real.sqrt 2 * r)
  have hT2 := min_le_right (termRank (support R a b) : ℝ) (4 * R - 2 * Real.sqrt 2 * r)
  constructor
  · -- the lower bound above the threshold
    have high : ∀ r : ℝ, (R : ℝ) + 1 ≤ Real.sqrt 2 * r → r ≤ R - 1 →
        4 * (R : ℝ) - 2 * Real.sqrt 2 * r - 16 ≤ termRank (annulus R r a b) := by
      intro r h1 h2
      obtain ⟨⟨h3, -⟩, θ, h4, -, h5⟩ := annulus_high (R := R) (r := r) a b (by linarith)
        (by nlinarith) h1 h2
      have h3 : (highLines R r a b : ℝ) ≤ termRank (annulus R r a b) + 8 := by exact_mod_cast h3
      linarith
    rcases lt_or_ge r ((R - 1 / 2) / Real.sqrt 2) with h | h
    · rw [termRank_annulus_eq_of_lt (by omega) a b hr0 h]
      linarith
    · rcases le_or_gt ((R : ℝ) + 1) (Real.sqrt 2 * r) with h1 | h1
      · have := high r h1 hrR
        linarith
      · have h2 : Real.sqrt 2 * (((R : ℝ) + 1) / Real.sqrt 2) = R + 1 := by field_simp
        have h3 := high (((R : ℝ) + 1) / Real.sqrt 2) h2.ge
          ((div_le_iff₀ hs).2 (by nlinarith))
        have h4 : r ≤ ((R : ℝ) + 1) / Real.sqrt 2 := (le_div_iff₀ hs).2 (by linarith)
        have h5 : (termRank (annulus R (((R : ℝ) + 1) / Real.sqrt 2) a b) : ℝ) ≤
            termRank (annulus R r a b) := by
          refine Nat.cast_le.2 (termRank_mono (finite_annulus _ _ _ _) fun p hp => ⟨?_, hp.2⟩)
          exact lt_of_le_of_lt (pow_le_pow_left₀ hr0 h4 2) hp.1
        have h6 : 2 * Real.sqrt 2 * (((R : ℝ) + 1) / Real.sqrt 2) = 2 * (R + 1) := by
          rw [mul_assoc, h2]
        linarith
  · rcases min_choice (termRank (support R a b) : ℝ) (4 * R - 2 * Real.sqrt 2 * r) with h | h <;>
      rw [h] <;> linarith

/-- `cor:annulus-uniform`(a), fixed `μ < 1/√2`: for all large `R`, at every centre, the
`μ`-annulus has the disk's term rank. -/
theorem mu_annulus_low {μ : ℝ} (h0 : 0 < μ) (h : μ < 1 / Real.sqrt 2) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ a b : ℝ,
      termRank (annulus R (μ * R) a b) = termRank (support R a b) := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h1 : 0 < 1 - μ * Real.sqrt 2 := by
    have := (lt_div_iff₀ hs).1 h; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (1 - μ * Real.sqrt 2))
  refine ⟨n + 1, fun R hR a b => termRank_annulus_eq_of_lt (by omega) a b (by positivity) ?_⟩
  have h2 : (n : ℝ) ≤ R := by exact_mod_cast (by omega : n ≤ R)
  have h3 := (div_lt_iff₀ h1).1 (hn.trans_le h2)
  rw [lt_div_iff₀ hs]
  nlinarith

lemma ncard_rows_le (R : ℕ) (a b : ℝ) : (rows (support R a b)).ncard ≤ 2 * R + 1 := by
  have hsub : rows (support R a b) ⊆ (Finset.Icc ⌈a - R⌉ ⌊a + R⌋ : Finset ℤ) := by
    intro i hi
    obtain ⟨j, hj⟩ := mem_rows.1 hi
    have := abs_le.1 (offsets_le (by positivity) hj).1
    rw [Finset.coe_Icc]
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset] at h1
  have h2 := card_Icc_ceil_floor_le (x := a - R) (y := a + R)
    (by have : (0 : ℝ) ≤ R := by positivity
        linarith)
  have h3 : ((Finset.Icc ⌈a - R⌉ ⌊a + R⌋).card : ℝ) ≤ ((2 * R + 1 : ℕ) : ℝ) := by
    push_cast; linarith
  exact h1.trans (by exact_mod_cast h3)

/-- `cor:annulus-uniform`(a), fixed `μ > 1/√2`: the structural deficiency is
`(2√2 μ - 2) R + O(1)`, with constant `19` for every `μ`, for all `R` large in terms of `μ`, at
every centre. The deficiency is measured from the disk's term rank and from both sides of the
minimal box of the disk. -/
theorem mu_annulus_high {μ : ℝ} (h : 1 / Real.sqrt 2 < μ) (h1 : μ < 1) :
    ∃ R₀ : ℕ, ∀ R : ℕ, R₀ ≤ R → ∀ a b : ℝ,
      |((termRank (support R a b) : ℝ) - termRank (annulus R (μ * R) a b)) -
        (2 * Real.sqrt 2 * μ - 2) * R| ≤ 19 ∧
      |(((rows (support R a b)).ncard : ℝ) - termRank (annulus R (μ * R) a b)) -
        (2 * Real.sqrt 2 * μ - 2) * R| ≤ 19 ∧
      |(((cols (support R a b)).ncard : ℝ) - termRank (annulus R (μ * R) a b)) -
        (2 * Real.sqrt 2 * μ - 2) * R| ≤ 19 := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have h0 : 0 < μ := lt_trans (by positivity) h
  have h2 : 0 < 2 * Real.sqrt 2 * μ - 2 := by
    have := (div_lt_iff₀ hs).1 h; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (2 * Real.sqrt 2 * μ - 2))
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - μ))
  refine ⟨n + m + 6, fun R hR a b => ?_⟩
  have h3 : (n : ℝ) ≤ R := by exact_mod_cast (by omega : n ≤ R)
  have h4 : (m : ℝ) ≤ R := by exact_mod_cast (by omega : m ≤ R)
  have h5 := (div_lt_iff₀ h2).1 (hn.trans_le h3)
  have h6 := (div_lt_iff₀ (by linarith : 0 < 1 - μ)).1 (hm.trans_le h4)
  obtain ⟨h7, h8⟩ := annulus_uniform (by omega : 6 ≤ R) a b (r := μ * R) (by positivity)
    (by linarith)
  obtain ⟨d1, d2⟩ := termRank_disk_bounds (by omega : 1 ≤ R) a b
  have e1 : 2 * (R : ℝ) - 1 ≤ termRank (support R a b) := by
    have : 2 * R ≤ termRank (support R a b) + 1 := by omega
    have : 2 * (R : ℝ) ≤ termRank (support R a b) + 1 := by exact_mod_cast this
    linarith
  have e2 : (termRank (support R a b) : ℝ) ≤ 2 * R := by exact_mod_cast d2
  rw [min_eq_right (by linarith)] at h7 h8
  have r1 : (termRank (support R a b) : ℝ) ≤ (rows (support R a b)).ncard := by
    exact_mod_cast termRank_le_rows (finite_support _ _ _)
  have r2 : ((rows (support R a b)).ncard : ℝ) ≤ 2 * R + 1 := by
    exact_mod_cast ncard_rows_le R a b
  have c1 : (termRank (support R a b) : ℝ) ≤ (cols (support R a b)).ncard := by
    exact_mod_cast termRank_le_cols (finite_support _ _ _)
  have c2 : ((cols (support R a b)).ncard : ℝ) ≤ 2 * R + 1 := by
    rw [cols_support]; exact_mod_cast ncard_rows_le R b a
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_le] <;> constructor <;> linarith

/-- `cor:annulus-uniform`(b): the lower bound for the unit-width closed annulus, and
`τ = (4 - 2√2) R + O(1)` with constant `13`, at every centre. -/
theorem unitAnnulus_bounds (hR : 6 ≤ R) (a b : ℝ) :
    (4 - 2 * Real.sqrt 2) * R - 14 + Real.sqrt 2 ≤ termRank (unitAnnulus R a b) ∧
    |(termRank (unitAnnulus R a b) : ℝ) - (4 - 2 * Real.sqrt 2) * R| ≤ 13 := by
  have hR' : (6 : ℝ) ≤ R := by exact_mod_cast hR
  have hs1 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h1 : (4 - 2 * Real.sqrt 2) * R - 14 + Real.sqrt 2 ≤ termRank (unitAnnulus R a b) := by
    obtain ⟨⟨h3, -⟩, θ, h4, -, h5⟩ := annulus_high (R := (R : ℝ) + 1 / 2) (r := R - 1 / 2) a b
      (by linarith) (by nlinarith [Real.sqrt_nonneg 2, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
      (by nlinarith) (by linarith)
    have h3 : (highLines (R + 1 / 2) (R - 1 / 2) a b : ℝ) ≤
        termRank (annulus (R + 1 / 2) (R - 1 / 2) a b) + 8 := by exact_mod_cast h3
    have h6 : (termRank (annulus (R + 1 / 2) (R - 1 / 2) a b) : ℝ) ≤
        termRank (unitAnnulus R a b) :=
      Nat.cast_le.2 (termRank_mono (finite_unitAnnulus _ _ _) fun p hp => ⟨hp.1.le, hp.2⟩)
    nlinarith
  have h2 := (outlines_le R (by omega) a b).2.2
  exact ⟨h1, abs_le.2 ⟨by linarith, by linarith⟩⟩

end LatticeDisk
