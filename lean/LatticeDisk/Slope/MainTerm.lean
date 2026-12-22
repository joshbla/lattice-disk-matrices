import LatticeDisk.Sawtooth
import LatticeDisk.Slope.ClassCount
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Step 3 and the Uniform Slope Theorem (`thm:slope`)

Evaluates the main sum `∑ min (Δ(x), h)` via comparison with `∫₀^ρ min (g t(x), h) dx =
ρ (g + h - √(g² + h²))`, splits the `A(x)` sawtooth sum at the monotonicity switch point of `Δ`,
applies `Sawtooth.sawtooth_sum_Icc_bound` to each of the three sawtooth sums per class pair,
and assembles `thm:slope` (`uniform_slope`).
-/

namespace LatticeDisk.Slope

open LatticeDisk LatticeDisk.Sawtooth MeasureTheory

/-- Tangent slope `t(x) = -f'(x) = x / √(ρ² - x²)` on `[0, ρ)`. -/
noncomputable def circT (ρ x : ℝ) : ℝ :=
  x / Real.sqrt (ρ ^ 2 - x ^ 2)

/-- Clamped tangent slope `min(g t(x), h)` written continuously on `[0, ρ]` without a singularity at `ρ`. -/
noncomputable def circPsi0 (ρ g h x : ℝ) : ℝ :=
  if x ≤ h * ρ / Real.sqrt (g ^ 2 + h ^ 2) then g * circT ρ x else h

/-- Clamped forward difference `φ(x) = min(Δ(x), h)`. -/
noncomputable def circPhi (ρ g h x : ℝ) : ℝ :=
  min (circDelta ρ g x) h

lemma circT_nonneg {ρ x : ℝ} (hx : 0 ≤ x) : 0 ≤ circT ρ x :=
  div_nonneg hx (Real.sqrt_nonneg _)

lemma circT_mono {ρ x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (h12 : x₁ ≤ x₂) (hx₂ : x₂ < ρ) :
    circT ρ x₁ ≤ circT ρ x₂ := by
  have hρ0 : 0 < ρ := by linarith
  have hpos2 : 0 < ρ ^ 2 - x₂ ^ 2 := by nlinarith
  have hpos1 : 0 < ρ ^ 2 - x₁ ^ 2 := by nlinarith
  have hsq2 : 0 < Real.sqrt (ρ ^ 2 - x₂ ^ 2) := Real.sqrt_pos.mpr hpos2
  have hsq1 : 0 < Real.sqrt (ρ ^ 2 - x₁ ^ 2) := Real.sqrt_pos.mpr hpos1
  have hsq_le : Real.sqrt (ρ ^ 2 - x₂ ^ 2) ≤ Real.sqrt (ρ ^ 2 - x₁ ^ 2) :=
    Real.sqrt_le_sqrt (by nlinarith)
  unfold circT
  calc x₁ / Real.sqrt (ρ ^ 2 - x₁ ^ 2)
      ≤ x₂ / Real.sqrt (ρ ^ 2 - x₁ ^ 2) := div_le_div_of_nonneg_right h12 hsq1.le
    _ ≤ x₂ / Real.sqrt (ρ ^ 2 - x₂ ^ 2) := div_le_div_of_nonneg_left (by linarith) hsq2 hsq_le

lemma hasDerivAt_circF {ρ x : ℝ} (hpos : 0 < ρ ^ 2 - x ^ 2) :
    HasDerivAt (circF ρ) (-circT ρ x) x := by
  unfold circF circT
  simpa [neg_div] using hasDerivAt_circ hpos

lemma circDelta_continuousOn (ρ g : ℝ) :
    ContinuousOn (circDelta ρ g) (Set.Icc 0 (ρ - g)) := by
  unfold circDelta circF
  fun_prop

lemma circDelta_mono {ρ g : ℝ} (hρ : 0 < ρ) (hg : 0 ≤ g) (hgρ : g ≤ ρ) :
    MonotoneOn (circDelta ρ g) (Set.Icc 0 (ρ - g)) := by
  refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (ρ - g)) (circDelta_continuousOn ρ g) ?_ ?_
  · intro x hx
    rw [interior_Icc] at hx
    have h1 : 0 < ρ ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 0 < ρ ^ 2 - (x + g) ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (circF ρ) (-circT ρ x) x := hasDerivAt_circF h1
    have hshift : HasDerivAt (fun t : ℝ => t + g) 1 x := by
      simpa using (hasDerivAt_id x).add_const g
    have hd2 : HasDerivAt (fun t : ℝ => circF ρ (t + g)) (-circT ρ (x + g)) x := by
      simpa [Function.comp_def] using (hasDerivAt_circF h2).comp x hshift
    exact (hd1.sub hd2).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Icc] at hx
    have h1 : 0 < ρ ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have h2 : 0 < ρ ^ 2 - (x + g) ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (circF ρ) (-circT ρ x) x := hasDerivAt_circF h1
    have hshift : HasDerivAt (fun t : ℝ => t + g) 1 x := by
      simpa using (hasDerivAt_id x).add_const g
    have hd2 : HasDerivAt (fun t : ℝ => circF ρ (t + g)) (-circT ρ (x + g)) x := by
      simpa [Function.comp_def] using (hasDerivAt_circF h2).comp x hshift
    change 0 ≤ deriv (fun t => circF ρ t - circF ρ (t + g)) x
    rw [(hd1.fun_sub hd2).deriv]
    have hle : circT ρ x ≤ circT ρ (x + g) := circT_mono hx.1.le (by linarith) (by linarith [hx.2])
    linarith

lemma circDelta_nonneg {ρ g x : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) :
    0 ≤ circDelta ρ g x := by
  unfold circDelta circF
  have : ρ ^ 2 - (x + g) ^ 2 ≤ ρ ^ 2 - x ^ 2 := by nlinarith
  linarith [Real.sqrt_le_sqrt this]

lemma circDelta_bounds {ρ g x : ℝ} (hg : 0 < g) (hx0 : 0 ≤ x) (hx1 : x < ρ - g) :
    g * circT ρ x ≤ circDelta ρ g x ∧ circDelta ρ g x ≤ g * circT ρ (x + g) := by
  have hlt : x < x + g := by linarith
  have hcont : ContinuousOn (circF ρ) (Set.Icc x (x + g)) := by
    unfold circF; fun_prop
  have hderiv : ∀ c ∈ Set.Ioo x (x + g), HasDerivAt (circF ρ) (-circT ρ c) c := by
    intro c hc
    have hpos : 0 < ρ ^ 2 - c ^ 2 := by nlinarith [hc.1, hc.2]
    exact hasDerivAt_circF hpos
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (circF ρ) (fun t => -circT ρ t) hlt hcont hderiv
  have hEq : circDelta ρ g x = g * circT ρ c := by
    unfold circDelta
    have hsub : x + g - x = g := by ring
    rw [hsub] at hslope
    have h1 : -circT ρ c * g = circF ρ (x + g) - circF ρ x := (eq_div_iff hg.ne').mp hslope
    linarith
  rw [hEq]
  constructor
  · exact mul_le_mul_of_nonneg_left (circT_mono hx0 hc.1.le (by linarith [hc.2])) hg.le
  · exact mul_le_mul_of_nonneg_left (circT_mono (by linarith [hc.1]) hc.2.le (by linarith)) hg.le

lemma circPhi_mono {ρ g h : ℝ} (hρ : 0 < ρ) (hg : 0 ≤ g) (hgρ : g ≤ ρ) :
    MonotoneOn (circPhi ρ g h) (Set.Icc 0 (ρ - g)) := by
  intro x hx y hy hxy
  exact min_le_min_right h (circDelta_mono hρ hg hgρ hx hy hxy)

lemma circPhi_continuousOn (ρ g h : ℝ) :
    ContinuousOn (circPhi ρ g h) (Set.Icc 0 (ρ - g)) := by
  unfold circPhi circDelta circF
  fun_prop

lemma circPhi_bounds {ρ g h x : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) (hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    0 ≤ circPhi ρ g h x ∧ circPhi ρ g h x ≤ 1 :=
  ⟨le_min (circDelta_nonneg hx hg) hh0, le_trans (min_le_right _ _) hh1⟩

/-- Monotone sum vs. 1D integral comparison on `[0, L]`. -/
lemma abs_sum_Icc_sub_integral_le_two {φ : ℝ → ℝ} {L u : ℝ} (hL : 0 ≤ L)
    (hu : u ∈ Set.Ico (0 : ℝ) 1)
    (hmono : MonotoneOn φ (Set.Icc 0 L))
    (hcont : ContinuousOn φ (Set.Icc 0 L))
    (hbd : ∀ x ∈ Set.Icc 0 L, 0 ≤ φ x ∧ φ x ≤ 1) :
    |∑ n ∈ Finset.Icc (0 : ℤ) ⌊L - u⌋, φ ((n : ℝ) + u) - ∫ x in (0 : ℝ)..L, φ x| ≤ 2 := by
  have hint_sub : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L → IntervalIntegrable φ volume a b := by
    intro a b ha hab hb
    exact (hcont.mono (by
      rw [Set.uIcc_of_le hab]
      exact fun x hx => ⟨le_trans ha hx.1, le_trans hx.2 hb⟩)).intervalIntegrable
  have hint_le_len : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ L →
      0 ≤ ∫ x in a..b, φ x ∧ ∫ x in a..b, φ x ≤ b - a := by
    intro a b ha hab hb
    refine ⟨intervalIntegral.integral_nonneg hab fun x hx => (hbd x ⟨by linarith [hx.1], by linarith [hx.2]⟩).1, ?_⟩
    calc ∫ x in a..b, φ x
        ≤ ∫ _x in a..b, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hab (hint_sub a b ha hab hb) intervalIntegrable_const
            fun x hx => (hbd x ⟨by linarith [hx.1], by linarith [hx.2]⟩).2
      _ = b - a := by simp
  by_cases hM : 0 ≤ ⌊L - u⌋
  · set k : ℕ := ⌊L - u⌋.toNat
    have hk_int : (k : ℤ) = ⌊L - u⌋ := Int.toNat_of_nonneg hM
    have hku_le : (k : ℝ) + u ≤ L := by
      have h1 : ((k : ℤ) : ℝ) ≤ L - u := by rw [hk_int]; exact Int.floor_le _
      push_cast at h1; linarith
    have hL_lt : L < (k : ℝ) + u + 1 := by
      have h1 : L - u < ((k : ℤ) : ℝ) + 1 := by rw [hk_int]; exact Int.lt_floor_add_one _
      push_cast at h1; linarith
    -- Rewrite Finset.Icc (0 : ℤ) (k : ℤ) as Finset.range (k + 1)
    have hsum_eq : ∑ n ∈ Finset.Icc (0 : ℤ) ⌊L - u⌋, φ ((n : ℝ) + u) =
        ∑ i ∈ Finset.range (k + 1), φ ((i : ℝ) + u) := by
      rw [← hk_int]
      refine Finset.sum_nbij (fun n : ℤ => n.toNat) ?_ ?_ ?_ ?_
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        simp only [Finset.mem_range]
        omega
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
        dsimp only at heq
        omega
      · intro i hi
        simp only [Finset.mem_coe, Finset.mem_range] at hi
        exact ⟨(i : ℤ), Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨Int.natCast_nonneg i, by omega⟩),
          Int.toNat_natCast i⟩
      · intro n hn
        simp only [Finset.mem_Icc] at hn
        have h1 : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
          have h2 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn.1
          exact_mod_cast h2
        rw [h1]
    -- Upper induction: ∑_{i < m} φ(i + u) ≤ ∫_u^{m + u} φ
    have hupper : ∀ m : ℕ, (m : ℝ) + u ≤ L →
        ∑ i ∈ Finset.range m, φ ((i : ℝ) + u) ≤ ∫ x in u..((m : ℝ) + u), φ x := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : (m : ℝ) + u ≤ L := by push_cast at hm; linarith
        rw [Finset.sum_range_succ, Nat.cast_succ,
          show (m : ℝ) + 1 + u = ((m : ℝ) + u) + 1 by ring]
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          (hint_sub u ((m : ℝ) + u) hu.1 (by linarith [Nat.cast_nonneg (α := ℝ) m]) hm')
          (hint_sub ((m : ℝ) + u) (((m : ℝ) + u) + 1) (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) m])
            (by linarith) (by push_cast at hm; linarith))).symm
        rw [hsplit]
        have hstep : φ ((m : ℝ) + u) ≤ ∫ x in ((m : ℝ) + u)..(((m : ℝ) + u) + 1), φ x := by
          calc φ ((m : ℝ) + u)
              = ∫ _x in ((m : ℝ) + u)..(((m : ℝ) + u) + 1), φ ((m : ℝ) + u) := by simp
            _ ≤ ∫ x in ((m : ℝ) + u)..(((m : ℝ) + u) + 1), φ x :=
                intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
                  (hint_sub ((m : ℝ) + u) (((m : ℝ) + u) + 1)
                    (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]) (by linarith)
                    (by push_cast at hm; linarith))
                  fun x hx => hmono ⟨by linarith [hu.1, Nat.cast_nonneg (α := ℝ) m], hm'⟩
                    ⟨by linarith [hx.1, hu.1, Nat.cast_nonneg (α := ℝ) m],
                     by push_cast at hm; linarith [hx.2]⟩ hx.1
        linarith [ih hm']
    -- Lower induction: ∫_u^{m + u} φ ≤ ∑_{i < m} φ(i + 1 + u)
    have hlower : ∀ m : ℕ, (m : ℝ) + u ≤ L →
        ∫ x in u..((m : ℝ) + u), φ x ≤ ∑ i ∈ Finset.range m, φ (((i + 1 : ℕ) : ℝ) + u) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm' : (m : ℝ) + u ≤ L := by push_cast at hm; linarith
        rw [Finset.sum_range_succ, Nat.cast_succ,
          show (m : ℝ) + 1 + u = ((m : ℝ) + u) + 1 by ring]
        have hsplit := (intervalIntegral.integral_add_adjacent_intervals
          (hint_sub u ((m : ℝ) + u) hu.1 (by linarith [Nat.cast_nonneg (α := ℝ) m]) hm')
          (hint_sub ((m : ℝ) + u) (((m : ℝ) + u) + 1) (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) m])
            (by linarith) (by push_cast at hm; linarith))).symm
        rw [hsplit]
        have hstep : ∫ x in ((m : ℝ) + u)..(((m : ℝ) + u) + 1), φ x ≤ φ (((m + 1 : ℕ) : ℝ) + u) := by
          calc ∫ x in ((m : ℝ) + u)..(((m : ℝ) + u) + 1), φ x
              ≤ ∫ _x in ((m : ℝ) + u)..(((m : ℝ) + u) + 1), φ (((m + 1 : ℕ) : ℝ) + u) :=
                intervalIntegral.integral_mono_on (by linarith)
                  (hint_sub ((m : ℝ) + u) (((m : ℝ) + u) + 1)
                    (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) m]) (by linarith)
                    (by push_cast at hm; linarith))
                  intervalIntegrable_const
                  fun x hx => hmono
                    ⟨by linarith [hx.1, hu.1, Nat.cast_nonneg (α := ℝ) m],
                     by push_cast at hm; linarith [hx.2]⟩
                    ⟨by push_cast; linarith [hu.1, Nat.cast_nonneg (α := ℝ) m], hm⟩
                    (by push_cast; linarith [hx.2])
            _ = φ (((m + 1 : ℕ) : ℝ) + u) := by simp
        have hstep' : ∫ x in ((m : ℝ) + u)..(((m : ℝ) + u) + 1), φ x ≤ φ ((m : ℝ) + u + 1) := by
          simpa [Nat.cast_add, Nat.cast_one, add_assoc, add_comm, add_left_comm] using hstep
        linarith [ih hm']
    -- Split ∫_0^L φ = ∫_0^u φ + ∫_u^{k+u} φ + ∫_{k+u}^L φ
    have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 u le_rfl hu.1 (by linarith [Nat.cast_nonneg (α := ℝ) k]))
      (hint_sub u ((k : ℝ) + u) hu.1 (by linarith [Nat.cast_nonneg (α := ℝ) k]) hku_le)).symm
    have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals
      (hint_sub 0 ((k : ℝ) + u) le_rfl (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]) hku_le)
      (hint_sub ((k : ℝ) + u) L (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]) hku_le le_rfl)).symm
    have hhead := hint_le_len 0 u le_rfl hu.1 (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have htail := hint_le_len ((k : ℝ) + u) L (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]) hku_le le_rfl
    rw [hsum_eq, abs_le]
    constructor
    · -- Lower bound: -2 ≤ sum - ∫_0^L φ
      have hlow := hlower k hku_le
      have hsum_ge : ∑ i ∈ Finset.range k, φ (((i + 1 : ℕ) : ℝ) + u) ≤
          ∑ i ∈ Finset.range (k + 1), φ ((i : ℝ) + u) := by
        rw [Finset.sum_range_succ']
        have h0 : 0 ≤ φ ((0 : ℕ) + u) :=
          (hbd ((0 : ℕ) + u) ⟨by simp [hu.1], by simp; linarith [Nat.cast_nonneg (α := ℝ) k]⟩).1
        linarith
      linarith [hhead.2, htail.2, hu.2, hL_lt]
    · -- Upper bound: sum - ∫_0^L φ ≤ 2
      have hup := hupper k hku_le
      rw [Finset.sum_range_succ]
      have hlast : φ ((k : ℝ) + u) ≤ 1 :=
        (hbd ((k : ℝ) + u) ⟨by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k], hku_le⟩).2
      linarith [hhead.1, htail.1]
  · -- Empty sum: ⌊L - u⌋ < 0, so L < u < 1
    push Not at hM
    have hL_lt : L < u := by
      have : L - u < (0 : ℤ) := Int.floor_lt.mp hM
      norm_cast at this
      linarith
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, zero_sub, abs_neg]
    have h0 := hint_le_len 0 L le_rfl hL le_rfl
    rw [abs_of_nonneg h0.1]
    linarith [h0.2, hu.2]

/-- Exact evaluation of `∫₀^ρ circPsi0 ρ g h x dx = ρ (g + h - √(g² + h²))`. -/
lemma integral_circPsi0 {ρ g h : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hh : 0 < h) :
    ∫ x in (0 : ℝ)..ρ, circPsi0 ρ g h x = ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2)) := by
  set r : ℝ := Real.sqrt (g ^ 2 + h ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = g ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  set x0 : ℝ := h * ρ / r
  have hx0_pos : 0 < x0 := by positivity
  have hx0_lt : x0 < ρ := by
    rw [div_lt_iff₀ hr_pos]
    have hlt : h < r := by
      rw [← Real.sqrt_sq hh.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg h) (by nlinarith)
    nlinarith
  have hsq_x0 : Real.sqrt (ρ ^ 2 - x0 ^ 2) = g * ρ / r := by
    have hnonneg : 0 ≤ g * ρ / r := by positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    dsimp only [x0]
    field_simp [hr_pos.ne']
    nlinarith [hr_sq]
  have hval_x0 : g * circT ρ x0 = h := by
    unfold circT
    rw [hsq_x0]
    dsimp only [x0]
    field_simp [hr_pos.ne', hg.ne', hρ.ne']
  -- Integrability on [0, x0] and [x0, ρ]
  have hint1 : IntervalIntegrable (circPsi0 ρ g h) volume 0 x0 := by
    have heq : Set.EqOn (circPsi0 ρ g h) (fun x => g * circT ρ x) (Set.uIcc 0 x0) := by
      intro x hx
      rw [Set.uIcc_of_le hx0_pos.le] at hx
      unfold circPsi0; rw [if_pos hx.2]
    have hcont : ContinuousOn (fun x => g * circT ρ x) (Set.uIcc 0 x0) := by
      rw [Set.uIcc_of_le hx0_pos.le]
      unfold circT
      refine continuousOn_const.mul (continuousOn_id.div ?_ ?_)
      · fun_prop
      · intro x hx
        have hpos : 0 < ρ ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, hx0_lt]
        exact (Real.sqrt_pos.mpr hpos).ne'
    exact hcont.intervalIntegrable.congr (heq.mono Set.uIoc_subset_uIcc).symm
  have hint2 : IntervalIntegrable (circPsi0 ρ g h) volume x0 ρ := by
    have heq : Set.EqOn (circPsi0 ρ g h) (fun _ => h) (Set.uIcc x0 ρ) := by
      intro x hx
      rw [Set.uIcc_of_le hx0_lt.le] at hx
      unfold circPsi0
      split_ifs with hle
      · have hx_eq : x = x0 := le_antisymm hle hx.1
        rw [hx_eq, hval_x0]
      · rfl
    exact intervalIntegrable_const.congr (heq.mono Set.uIoc_subset_uIcc).symm
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  -- Evaluate first integral via FTC on F(x) = -g * √(ρ² - x²)
  have hI1 : ∫ x in (0 : ℝ)..x0, circPsi0 ρ g h x = g * ρ - g ^ 2 * ρ / r := by
    have hcongr : ∫ x in (0 : ℝ)..x0, circPsi0 ρ g h x = ∫ x in (0 : ℝ)..x0, g * circT ρ x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hx0_pos.le] at hx
      unfold circPsi0; rw [if_pos hx.2]
    rw [hcongr]
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) x0,
        HasDerivAt (fun t => -g * Real.sqrt (ρ ^ 2 - t ^ 2)) (g * circT ρ x) x := by
      intro x hx
      rw [Set.uIcc_of_le hx0_pos.le] at hx
      have hpos : 0 < ρ ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, hx0_lt]
      have hd := (hasDerivAt_circ hpos).const_mul (-g)
      refine hd.congr_deriv ?_
      unfold circT
      ring
    have hint_g : IntervalIntegrable (fun x => g * circT ρ x) volume 0 x0 := by
      unfold circT
      refine (continuousOn_const.mul (continuousOn_id.div ?_ ?_)).intervalIntegrable
      · fun_prop
      · intro x hx
        rw [Set.uIcc_of_le hx0_pos.le] at hx
        have hpos : 0 < ρ ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, hx0_lt]
        exact (Real.sqrt_pos.mpr hpos).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_g, hsq_x0]
    have h0 : Real.sqrt (ρ ^ 2 - (0 : ℝ) ^ 2) = ρ := by
      rw [zero_pow (by norm_num), sub_zero, Real.sqrt_sq hρ.le]
    rw [h0]
    ring
  -- Evaluate second integral = h * (ρ - x0)
  have hI2 : ∫ x in x0..ρ, circPsi0 ρ g h x = h * ρ - h ^ 2 * ρ / r := by
    have hcongr : ∫ x in x0..ρ, circPsi0 ρ g h x = ∫ _x in x0..ρ, h := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le hx0_lt.le] at hx
      unfold circPsi0
      split_ifs with hle
      · rw [le_antisymm hle hx.1, hval_x0]
      · rfl
    rw [hcongr, intervalIntegral.integral_const, smul_eq_mul]
    dsimp only [x0]
    ring
  rw [hI1, hI2]
  field_simp [hr_pos.ne']
  nlinarith [hr_sq]

lemma circPsi0_eq_min {ρ g h x : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hh : 0 < h)
    (hx0 : 0 ≤ x) (hx1 : x < ρ) :
    circPsi0 ρ g h x = min (g * circT ρ x) h := by
  set r : ℝ := Real.sqrt (g ^ 2 + h ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = g ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  set x0 : ℝ := h * ρ / r
  have hx0_pos : 0 < x0 := by positivity
  have hx0_lt : x0 < ρ := by
    rw [div_lt_iff₀ hr_pos]
    have hlt : h < r := by
      rw [← Real.sqrt_sq hh.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg h) (by nlinarith)
    nlinarith
  have hsq_x0 : Real.sqrt (ρ ^ 2 - x0 ^ 2) = g * ρ / r := by
    have hnonneg : 0 ≤ g * ρ / r := by positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    dsimp only [x0]
    field_simp [hr_pos.ne']
    nlinarith [hr_sq]
  have hval_x0 : g * circT ρ x0 = h := by
    unfold circT
    rw [hsq_x0]
    dsimp only [x0]
    field_simp [hr_pos.ne', hg.ne', hρ.ne']
  unfold circPsi0
  split_ifs with hle
  · rw [min_eq_left]
    rw [← hval_x0]
    exact mul_le_mul_of_nonneg_left (circT_mono hx0 hle hx0_lt) hg.le
  · push Not at hle
    rw [min_eq_right]
    rw [← hval_x0]
    exact mul_le_mul_of_nonneg_left (circT_mono hx0_pos.le hle.le hx1) hg.le

lemma circPsi0_continuousOn {ρ g h : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hh : 0 < h) :
    ContinuousOn (circPsi0 ρ g h) (Set.Icc 0 ρ) := by
  set r : ℝ := Real.sqrt (g ^ 2 + h ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have hr_sq : r ^ 2 = g ^ 2 + h ^ 2 := Real.sq_sqrt (by positivity)
  set x0 : ℝ := h * ρ / r
  have hx0_pos : 0 < x0 := by positivity
  have hx0_lt : x0 < ρ := by
    rw [div_lt_iff₀ hr_pos]
    have hlt : h < r := by
      rw [← Real.sqrt_sq hh.le]
      exact Real.sqrt_lt_sqrt (sq_nonneg h) (by nlinarith)
    nlinarith
  have hsq_x0 : Real.sqrt (ρ ^ 2 - x0 ^ 2) = g * ρ / r := by
    have hnonneg : 0 ≤ g * ρ / r := by positivity
    rw [← Real.sqrt_sq hnonneg]
    congr 1
    dsimp only [x0]
    field_simp [hr_pos.ne']
    nlinarith [hr_sq]
  have hval_x0 : g * circT ρ x0 = h := by
    unfold circT
    rw [hsq_x0]
    dsimp only [x0]
    field_simp [hr_pos.ne', hg.ne', hρ.ne']
  have hunion : Set.Icc (0 : ℝ) ρ = Set.Icc 0 x0 ∪ Set.Icc x0 ρ :=
    (Set.Icc_union_Icc_eq_Icc hx0_pos.le hx0_lt.le).symm
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc
  · have hcont : ContinuousOn (fun x => g * circT ρ x) (Set.Icc 0 x0) := by
      unfold circT
      refine continuousOn_const.mul (continuousOn_id.div ?_ ?_)
      · fun_prop
      · intro x hx
        have hpos : 0 < ρ ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2, hx0_lt]
        exact (Real.sqrt_pos.mpr hpos).ne'
    exact hcont.congr fun x hx => by unfold circPsi0; rw [if_pos hx.2]
  · refine ContinuousOn.congr (f := fun _ => h) continuousOn_const fun x hx => ?_
    unfold circPsi0
    split_ifs with hle
    · rw [le_antisymm hle hx.1, hval_x0]
    · rfl

lemma circPsi0_bounds {ρ g h x : ℝ} (hρ : 0 < ρ) (hg : 0 < g) (hh : 0 < h)
    (hx : x ∈ Set.Icc 0 ρ) :
    0 ≤ circPsi0 ρ g h x ∧ circPsi0 ρ g h x ≤ h := by
  by_cases hlt : x < ρ
  · rw [circPsi0_eq_min hρ hg hh hx.1 hlt]
    exact ⟨le_min (mul_nonneg hg.le (circT_nonneg hx.1)) hh.le, min_le_right _ _⟩
  · have hxeq : x = ρ := le_antisymm hx.2 (le_of_not_gt hlt)
    rw [hxeq]
    unfold circPsi0
    have hlt' : h * ρ / Real.sqrt (g ^ 2 + h ^ 2) < ρ := by
      have hr_pos : 0 < Real.sqrt (g ^ 2 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
      rw [div_lt_iff₀ hr_pos]
      have h1 : h < Real.sqrt (g ^ 2 + h ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq hh.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg h) (by nlinarith)
      nlinarith
    rw [if_neg (not_le.mpr hlt')]
    exact ⟨hh.le, le_rfl⟩

/-- Step 3 for a single nonempty class pair: main sum vs. `ρ * (g + h - √(g² + h²))`. -/
theorem main_term_pair_bound {ρ g h u : ℝ} (hρ : 1 ≤ ρ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hh0 : 0 < h) (hh1 : h ≤ 1)
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    |∑ n ∈ Finset.Icc (0 : ℤ) ⌊ρ - g - u⌋, min (circDelta ρ g ((n : ℝ) + u)) h -
      ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2))| ≤ 3 := by
  have hρ0 : 0 < ρ := by linarith
  have hL : 0 ≤ ρ - g := by linarith
  have hsum_int : |∑ n ∈ Finset.Icc (0 : ℤ) ⌊ρ - g - u⌋, circPhi ρ g h ((n : ℝ) + u) -
      ∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x| ≤ 2 :=
    abs_sum_Icc_sub_integral_le_two hL hu (circPhi_mono hρ0 hg0.le (by linarith))
      (circPhi_continuousOn ρ g h) (fun x hx => circPhi_bounds hx.1 hg0.le hh0.le hh1)
  have hint_psi : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ ρ →
      IntervalIntegrable (circPsi0 ρ g h) volume a b := by
    intro a b ha hab hb
    exact ((circPsi0_continuousOn hρ0 hg0 hh0).mono (by
      rw [Set.uIcc_of_le hab]
      exact fun x hx => ⟨le_trans ha hx.1, le_trans hx.2 hb⟩)).intervalIntegrable
  have hint_phi : IntervalIntegrable (circPhi ρ g h) volume 0 (ρ - g) := by
    exact ((circPhi_continuousOn ρ g h).mono (by rw [Set.uIcc_of_le hL])).intervalIntegrable
  -- Compare ∫₀^{ρ-g} φ with ∫₀^{ρ-g} ψ₀ and ∫_g^ρ ψ₀
  have hle_left : ∫ x in (0 : ℝ)..(ρ - g), circPsi0 ρ g h x ≤
      ∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x := by
    by_cases hL0 : ρ - g = 0
    · simp [hL0]
    · have hLpos : 0 < ρ - g := lt_of_le_of_ne hL (Ne.symm hL0)
      refine intervalIntegral.integral_mono_on hL (hint_psi 0 (ρ - g) le_rfl hL (by linarith))
        hint_phi fun x hx => ?_
      by_cases hxlt : x < ρ - g
      · rw [circPsi0_eq_min hρ0 hg0 hh0 hx.1 (by linarith)]
        exact min_le_min_right h (circDelta_bounds hg0 hx.1 hxlt).1
      · -- At the right endpoint x = ρ - g, take the left limit of the inequality on [0, ρ - g)
        have hxeq : x = ρ - g := le_antisymm hx.2 (le_of_not_gt hxlt)
        rw [hxeq]
        have h1 : Filter.Tendsto (circPsi0 ρ g h) (nhdsWithin (ρ - g) (Set.Ico 0 (ρ - g)))
            (nhds (circPsi0 ρ g h (ρ - g))) :=
          ((circPsi0_continuousOn hρ0 hg0 hh0) (ρ - g) ⟨hL, by linarith⟩).mono_left
            (nhdsWithin_mono _ fun y hy => ⟨hy.1, by linarith [hy.2]⟩)
        have h2 : Filter.Tendsto (circPhi ρ g h) (nhdsWithin (ρ - g) (Set.Ico 0 (ρ - g)))
            (nhds (circPhi ρ g h (ρ - g))) :=
          ((circPhi_continuousOn ρ g h) (ρ - g) ⟨hL, le_rfl⟩).mono_left
            (nhdsWithin_mono _ fun y hy => ⟨hy.1, hy.2.le⟩)
        have : (nhdsWithin (ρ - g) (Set.Ico (0 : ℝ) (ρ - g))).NeBot :=
          right_nhdsWithin_Ico_neBot hLpos
        refine le_of_tendsto_of_tendsto h1 h2 (eventually_nhdsWithin_of_forall fun y hy => ?_)
        rw [circPsi0_eq_min hρ0 hg0 hh0 hy.1 (by linarith [hy.2])]
        exact min_le_min_right h (circDelta_bounds hg0 hy.1 hy.2).1
  have hle_right : ∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x ≤
      ∫ s in g..ρ, circPsi0 ρ g h s := by
    have hshift : ∫ x in (0 : ℝ)..(ρ - g), circPsi0 ρ g h (x + g) =
        ∫ s in g..ρ, circPsi0 ρ g h s := by
      simp [intervalIntegral.integral_comp_add_right]
    rw [← hshift]
    have hint_shift : IntervalIntegrable (fun x => circPsi0 ρ g h (x + g)) volume 0 (ρ - g) := by
      have hcont : ContinuousOn (fun x => circPsi0 ρ g h (x + g)) (Set.uIcc 0 (ρ - g)) := by
        rw [Set.uIcc_of_le hL]
        exact (circPsi0_continuousOn hρ0 hg0 hh0).comp (continuousOn_id.add continuousOn_const)
          fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
      exact hcont.intervalIntegrable
    refine intervalIntegral.integral_mono_on hL hint_phi hint_shift fun x hx => ?_
    by_cases hxlt : x < ρ - g
    · rw [circPsi0_eq_min hρ0 hg0 hh0 (by linarith [hx.1]) (by linarith)]
      exact min_le_min_right h (circDelta_bounds hg0 hx.1 hxlt).2
    · have hxeq : x = ρ - g := le_antisymm hx.2 (le_of_not_gt hxlt)
      rw [hxeq, sub_add_cancel]
      have hlt' : h * ρ / Real.sqrt (g ^ 2 + h ^ 2) < ρ := by
        have hr_pos : 0 < Real.sqrt (g ^ 2 + h ^ 2) := Real.sqrt_pos.mpr (by positivity)
        rw [div_lt_iff₀ hr_pos]
        have h1 : h < Real.sqrt (g ^ 2 + h ^ 2) := by
          conv_lhs => rw [← Real.sqrt_sq hh0.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg h) (by nlinarith)
        nlinarith
      unfold circPsi0 circPhi
      rw [if_neg (not_le.mpr hlt')]
      exact min_le_right _ _
  -- Compare ∫₀^{ρ-g} ψ₀ and ∫_g^ρ ψ₀ with ∫₀^ρ ψ₀
  have hsplit_right := intervalIntegral.integral_add_adjacent_intervals
    (hint_psi 0 (ρ - g) le_rfl hL (by linarith))
    (hint_psi (ρ - g) ρ hL (by linarith) le_rfl)
  have hsplit_left := intervalIntegral.integral_add_adjacent_intervals
    (hint_psi 0 g le_rfl hg0.le (by linarith))
    (hint_psi g ρ hg0.le (by linarith) le_rfl)
  have htail_le : ∫ x in (ρ - g)..ρ, circPsi0 ρ g h x ≤ 1 := by
    calc ∫ x in (ρ - g)..ρ, circPsi0 ρ g h x
        ≤ ∫ _x in (ρ - g)..ρ, h :=
          intervalIntegral.integral_mono_on (by linarith) (hint_psi (ρ - g) ρ hL (by linarith) le_rfl)
            intervalIntegrable_const fun x hx => (circPsi0_bounds hρ0 hg0 hh0 ⟨by linarith [hx.1], hx.2⟩).2
      _ = g * h := by simp
      _ ≤ 1 := by nlinarith
  have hhead_nonneg : 0 ≤ ∫ x in (0 : ℝ)..g, circPsi0 ρ g h x :=
    intervalIntegral.integral_nonneg hg0.le fun x hx =>
      (circPsi0_bounds hρ0 hg0 hh0 ⟨hx.1, by linarith [hx.2]⟩).1
  have htail_nonneg : 0 ≤ ∫ x in (ρ - g)..ρ, circPsi0 ρ g h x :=
    intervalIntegral.integral_nonneg (by linarith) fun x hx =>
      (circPsi0_bounds hρ0 hg0 hh0 ⟨by linarith [hx.1], hx.2⟩).1
  have hhead_le : ∫ x in (0 : ℝ)..g, circPsi0 ρ g h x ≤ 1 := by
    calc ∫ x in (0 : ℝ)..g, circPsi0 ρ g h x
        ≤ ∫ _x in (0 : ℝ)..g, h :=
          intervalIntegral.integral_mono_on hg0.le (hint_psi 0 g le_rfl hg0.le (by linarith))
            intervalIntegrable_const fun x hx => (circPsi0_bounds hρ0 hg0 hh0 ⟨hx.1, by linarith [hx.2]⟩).2
      _ = g * h := by simp
      _ ≤ 1 := by nlinarith
  have hint_exact := integral_circPsi0 hρ0 hg0 hh0
  have hint_diff : |(∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x) -
      ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2))| ≤ 1 := by
    rw [← hint_exact, abs_le]
    have hle_right' : ∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x ≤ ∫ x in g..ρ, circPsi0 ρ g h x :=
      hle_right
    constructor <;> linarith [hle_left, hle_right', hsplit_right, hsplit_left, htail_le, hhead_nonneg]
  have htri : |∑ n ∈ Finset.Icc (0 : ℤ) ⌊ρ - g - u⌋, circPhi ρ g h ((n : ℝ) + u) -
      ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2))| ≤
      |∑ n ∈ Finset.Icc (0 : ℤ) ⌊ρ - g - u⌋, circPhi ρ g h ((n : ℝ) + u) -
        ∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x| +
      |(∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x) - ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2))| := by
    calc |∑ n ∈ Finset.Icc (0 : ℤ) ⌊ρ - g - u⌋, circPhi ρ g h ((n : ℝ) + u) -
            ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2))|
        = |(∑ n ∈ Finset.Icc (0 : ℤ) ⌊ρ - g - u⌋, circPhi ρ g h ((n : ℝ) + u) -
            ∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x) +
           ((∫ x in (0 : ℝ)..(ρ - g), circPhi ρ g h x) -
            ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2)))| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have hres : |∑ n ∈ Finset.Icc (0 : ℤ) ⌊ρ - g - u⌋, circPhi ρ g h ((n : ℝ) + u) -
      ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2))| ≤ 3 := by linarith
  exact hres

/-- Bound on the `A(x)` sawtooth sum by splitting `Icc 0 M` at the monotonicity switch point of `Δ`. -/
lemma sawtooth_circA_bound {ρ g h u v : ℝ} (hρ : 1 ≤ ρ)
    (hg0 : 0 < g) (hg1 : g ≤ 1) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    |∑ n ∈ Finset.Icc (0 : ℤ) ⌊ρ - g - u⌋, psi (circA ρ g h ((n : ℝ) + u) - v)| ≤
      2200 * ρ ^ ((2 : ℝ) / 3) := by
  have hρ0 : 0 < ρ := by linarith
  set M : ℤ := ⌊ρ - g - u⌋
  set S1 : Finset ℤ := (Finset.Icc (0 : ℤ) M).filter (fun n => circDelta ρ g ((n : ℝ) + u) ≤ h)
  set S2 : Finset ℤ := (Finset.Icc (0 : ℤ) M).filter (fun n => h < circDelta ρ g ((n : ℝ) + u))
  have hdisj : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [S1, S2, Finset.mem_filter] at h1 h2
    linarith
  have hunion : Finset.Icc (0 : ℤ) M = S1 ∪ S2 := by
    ext n
    simp only [Finset.mem_union, S1, S2, Finset.mem_filter]
    constructor
    · intro hn
      rcases le_or_gt (circDelta ρ g ((n : ℝ) + u)) h with hle | hgt
      · exact Or.inl ⟨hn, hle⟩
      · exact Or.inr ⟨hn, hgt⟩
    · rintro (⟨hn, _⟩ | ⟨hn, _⟩) <;> exact hn
  have hmono : MonotoneOn (circDelta ρ g) (Set.Icc 0 (ρ - g)) :=
    circDelta_mono hρ0 hg0.le (by linarith)
  have hmem_dom : ∀ n ∈ Finset.Icc (0 : ℤ) M, (n : ℝ) + u ∈ Set.Icc 0 (ρ - g) := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    have h0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have h1 : (n : ℝ) ≤ ρ - g - u := Int.le_floor.mp hn.2
    exact ⟨by linarith [hu.1], by linarith⟩
  have hS1_bound : |∑ n ∈ S1, psi (circA ρ g h ((n : ℝ) + u) - v)| ≤ 1100 * ρ ^ ((2 : ℝ) / 3) := by
    by_cases hne : S1.Nonempty
    · have hconv : ∀ x ∈ S1, ∀ y ∈ S1, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ S1 := by
        intro x hx y hy z hxz hzy
        simp only [S1, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hz_le : (z : ℝ) + u ≤ (y : ℝ) + u := by
          have : (z : ℝ) ≤ (y : ℝ) := by exact_mod_cast hzy
          linarith
        exact le_trans (hmono (hmem_dom z (Finset.mem_Icc.mpr ⟨by omega, by omega⟩))
          (hmem_dom y (Finset.mem_Icc.mpr hy.1)) hz_le) hy.2
      have heqIcc := finset_eq_Icc_of_convex hne hconv
      have hrew : ∑ n ∈ S1, psi (circA ρ g h ((n : ℝ) + u) - v) =
          ∑ n ∈ Finset.Icc (S1.min' hne) (S1.max' hne),
            psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + (u + g)) ^ 2) - v) := by
        conv_lhs => rw [heqIcc]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← heqIcc] at hn
        have hle : circDelta ρ g ((n : ℝ) + u) ≤ h := (Finset.mem_filter.mp hn).2
        have hA : circA ρ g h ((n : ℝ) + u) = circF ρ ((n : ℝ) + u + g) := by
          unfold circDelta at hle
          unfold circA
          exact max_eq_left (by linarith)
        rw [hA, circF]
        congr 4; ring
      rw [hrew]
      refine sawtooth_sum_Icc_bound hρ fun n hn => ?_
      rw [← heqIcc] at hn
      have hd := hmem_dom n (Finset.mem_filter.mp hn).1
      exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
      positivity
  have hS2_bound : |∑ n ∈ S2, psi (circA ρ g h ((n : ℝ) + u) - v)| ≤ 1100 * ρ ^ ((2 : ℝ) / 3) := by
    by_cases hne : S2.Nonempty
    · have hconv : ∀ x ∈ S2, ∀ y ∈ S2, ∀ z : ℤ, x ≤ z → z ≤ y → z ∈ S2 := by
        intro x hx y hy z hxz hzy
        simp only [S2, Finset.mem_filter, Finset.mem_Icc] at hx hy ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        have hx_le : (x : ℝ) + u ≤ (z : ℝ) + u := by
          have : (x : ℝ) ≤ (z : ℝ) := by exact_mod_cast hxz
          linarith
        exact lt_of_lt_of_le hx.2 (hmono (hmem_dom x (Finset.mem_Icc.mpr hx.1))
          (hmem_dom z (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)) hx_le)
      have heqIcc := finset_eq_Icc_of_convex hne hconv
      have hrew : ∑ n ∈ S2, psi (circA ρ g h ((n : ℝ) + u) - v) =
          ∑ n ∈ Finset.Icc (S2.min' hne) (S2.max' hne),
            psi (Real.sqrt (ρ ^ 2 - ((n : ℝ) + u) ^ 2) - (v + h)) := by
        conv_lhs => rw [heqIcc]
        refine Finset.sum_congr rfl fun n hn => ?_
        rw [← heqIcc] at hn
        have hgt : h < circDelta ρ g ((n : ℝ) + u) := (Finset.mem_filter.mp hn).2
        have hA : circA ρ g h ((n : ℝ) + u) = circF ρ ((n : ℝ) + u) - h := by
          unfold circDelta at hgt
          unfold circA
          exact max_eq_right (by linarith)
        rw [hA, circF]
        congr 1; ring
      rw [hrew]
      refine sawtooth_sum_Icc_bound hρ fun n hn => ?_
      rw [← heqIcc] at hn
      have hd := hmem_dom n (Finset.mem_filter.mp hn).1
      exact ⟨hd.1, by linarith [hd.2]⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty, abs_zero]
      positivity
  rw [hunion, Finset.sum_union hdisj]
  calc |∑ n ∈ S1, psi (circA ρ g h ((n : ℝ) + u) - v) +
        ∑ n ∈ S2, psi (circA ρ g h ((n : ℝ) + u) - v)|
      ≤ |∑ n ∈ S1, psi (circA ρ g h ((n : ℝ) + u) - v)| +
        |∑ n ∈ S2, psi (circA ρ g h ((n : ℝ) + u) - v)| := abs_add_le _ _
    _ ≤ 1100 * ρ ^ ((2 : ℝ) / 3) + 1100 * ρ ^ ((2 : ℝ) / 3) := by linarith
    _ = 2200 * ρ ^ ((2 : ℝ) / 3) := by ring

/-- Combined Steps 1–4 bound for a single class pair `(i, j)` (empty or nonempty). -/
theorem cornersInClass_approx {a b ρ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (hρ : 1 ≤ ρ) (i j : Fin 2) :
    |((cornersInClass ρ a b i j).ncard : ℝ) -
      ρ * (classGap a i + classGap b j - Real.sqrt ((classGap a i) ^ 2 + (classGap b j) ^ 2))| ≤
      3304 * ρ ^ ((2 : ℝ) / 3) := by
  have hg_Icc := classGap_mem_Icc ha i
  have hh_Icc := classGap_mem_Icc hb j
  have hrpow : (1 : ℝ) ≤ ρ ^ ((2 : ℝ) / 3) := Real.one_le_rpow hρ (by norm_num)
  by_cases hg : 0 < classGap a i
  · by_cases hh : 0 < classGap b j
    · set g := classGap a i
      set h := classGap b j
      set u := classShift a i
      set v := classShift b j
      set M : ℤ := ⌊ρ - g - u⌋
      have hu := classShift_mem_Ico ha hg
      have hstep2 := cornersInClass_step2 ha hb hρ hg hh
      have hmain := main_term_pair_bound hρ hg hg_Icc.2 hh hh_Icc.2 hu
      have hpsiF : |∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circF ρ ((n : ℝ) + u) - v)| ≤
          1100 * ρ ^ ((2 : ℝ) / 3) := by
        refine sawtooth_sum_Icc_bound hρ fun n hn => ?_
        simp only [Finset.mem_Icc] at hn
        have h0 : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
        have h1 : (n : ℝ) ≤ ρ - g - u := Int.le_floor.mp hn.2
        exact ⟨by linarith [hu.1], by linarith⟩
      have hpsiA := sawtooth_circA_bound (v := v) (h := h) hρ hg hg_Icc.2 hu
      set S_main := ∑ n ∈ Finset.Icc (0 : ℤ) M, min (circDelta ρ g ((n : ℝ) + u)) h
      set S_F := ∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circF ρ ((n : ℝ) + u) - v)
      set S_A := ∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circA ρ g h ((n : ℝ) + u) - v)
      have hdecomp : ((cornersInClass ρ a b i j).ncard : ℝ) -
          ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2)) =
          (((cornersInClass ρ a b i j).ncard : ℝ) - (S_main - S_F + S_A)) +
          (S_main - ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2))) - S_F + S_A := by ring
      rw [hdecomp]
      have htri1 := abs_add_le
        ((((cornersInClass ρ a b i j).ncard : ℝ) - (S_main - S_F + S_A)) +
          (S_main - ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2))) - S_F) S_A
      have htri2 := abs_sub
        ((((cornersInClass ρ a b i j).ncard : ℝ) - (S_main - S_F + S_A)) +
          (S_main - ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2)))) S_F
      have htri3 := abs_add_le
        (((cornersInClass ρ a b i j).ncard : ℝ) - (S_main - S_F + S_A))
        (S_main - ρ * (g + h - Real.sqrt (g ^ 2 + h ^ 2)))
      linarith
    · have hh0 : classGap b j = 0 := le_antisymm (le_of_not_gt hh) hh_Icc.1
      have hempty : cornersInClass ρ a b i j = ∅ := by
        ext p
        simp only [cornersInClass, foldedClass, Set.mem_inter_iff, Set.mem_prod,
          Set.mem_empty_iff_false, iff_false, not_and]
        intro _ _ hy
        rw [if_neg hh] at hy
        exact hy
      rw [hempty, Set.ncard_empty, Nat.cast_zero, hh0]
      have hsq : Real.sqrt ((classGap a i) ^ 2 + (0 : ℝ) ^ 2) = classGap a i := by
        rw [zero_pow (by norm_num), add_zero, Real.sqrt_sq hg_Icc.1]
      rw [hsq]
      norm_num
      positivity
  · have hg0 : classGap a i = 0 := le_antisymm (le_of_not_gt hg) hg_Icc.1
    have hempty : cornersInClass ρ a b i j = ∅ := by
      ext p
      simp only [cornersInClass, foldedClass, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hx _
      rw [if_neg hg] at hx
      exact hx
    rw [hempty, Set.ncard_empty, Nat.cast_zero, hg0]
    have hsq : Real.sqrt ((0 : ℝ) ^ 2 + (classGap b j) ^ 2) = classGap b j := by
      rw [zero_pow (by norm_num), zero_add, Real.sqrt_sq hh_Icc.1]
    rw [hsq]
    norm_num
    positivity

lemma sum_class_main_eq_slope (a b ρ : ℝ) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      ρ * (classGap a i + classGap b j - Real.sqrt ((classGap a i) ^ 2 + (classGap b j) ^ 2)) =
      slope a b * ρ := by
  rw [slope_eq]
  simp [Fin.sum_univ_two, classGap, gapPair]
  ring

/-- Explicit-constant form of the Uniform Slope Theorem (`thm:slope`): for every real `ρ ≥ 1`,
every `(a, b) ∈ [0, 1/2]²`, and every field `F`,
`|rank_F D_ρ(a, b) - c(a, b) * ρ| ≤ 13216 * ρ^(2/3)`. -/
theorem uniform_slope_explicit {ρ a b : ℝ} (hρ : 1 ≤ ρ)
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (F : Type*) [Field F] :
    |(((disk F ρ a b).eRank.toNat : ℕ) : ℝ) - slope a b * ρ| ≤
      13216 * ρ ^ ((2 : ℝ) / 3) := by
  rw [eRank_disk, ENat.toNat_natCast, ncard_corners_eq_sum_classes ha hb ρ, ← sum_class_main_eq_slope]
  simp only [Nat.cast_sum, ← Finset.sum_sub_distrib]
  calc |∑ i : Fin 2, ∑ j : Fin 2, (((cornersInClass ρ a b i j).ncard : ℝ) -
          ρ * (classGap a i + classGap b j - Real.sqrt ((classGap a i) ^ 2 + (classGap b j) ^ 2)))|
      ≤ ∑ i : Fin 2, |∑ j : Fin 2, (((cornersInClass ρ a b i j).ncard : ℝ) -
          ρ * (classGap a i + classGap b j - Real.sqrt ((classGap a i) ^ 2 + (classGap b j) ^ 2)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 2, ∑ j : Fin 2, |((cornersInClass ρ a b i j).ncard : ℝ) -
          ρ * (classGap a i + classGap b j - Real.sqrt ((classGap a i) ^ 2 + (classGap b j) ^ 2))| :=
        Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin 2, ∑ _j : Fin 2, (3304 * ρ ^ ((2 : ℝ) / 3)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => cornersInClass_approx ha hb hρ i j
    _ = 13216 * ρ ^ ((2 : ℝ) / 3) := by simp; ring

/-- **Theorem (`thm:slope`, Uniform slope theorem).**
There exists an absolute constant `C > 0` such that for every real radius `ρ ≥ 1`, every
`(a, b) ∈ Ω = [0, 1/2]²`, and every field `F`,
`|rank_F D_ρ(a, b) - c(a, b) * ρ| ≤ C * ρ^(2/3)`. -/
theorem uniform_slope.{u} :
    ∃ C : ℝ, 0 < C ∧
      ∀ (ρ a b : ℝ), 1 ≤ ρ → (a, b) ∈ Omega →
        ∀ (F : Type u) [Field F],
          |(((disk F ρ a b).eRank.toNat : ℕ) : ℝ) - slope a b * ρ| ≤
            C * ρ ^ ((2 : ℝ) / 3) :=
  ⟨13216, by norm_num, fun _ _ _ hρ hab F _ => uniform_slope_explicit hρ hab.1 hab.2 F⟩

end LatticeDisk.Slope
