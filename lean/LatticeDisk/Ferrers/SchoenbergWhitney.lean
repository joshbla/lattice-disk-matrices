import Mathlib

/-!
# Nonvanishing of interlacing truncated-power determinants

The part of the Schoenberg--Whitney theorem used in the paper: if `y` and `z` are strictly
increasing and `y s < z s < y (s + m + 1)`, then `det ((z s - y j)_+^m) ≠ 0`.

The proof counts sign changes. A vanishing combination of the columns is a spline with too many
zeros; integrating backwards (Rolle) produces a step function that alternates in sign more often
than it has values.
-/

namespace LatticeDisk.Ferrers

open Finset Polynomial

/-- The truncated power `(x)_+^m`, with the paper's convention `(x)_+^0 = 1{x > 0}`. -/
noncomputable def tpow (m : ℕ) (x : ℝ) : ℝ := if 0 < x then x ^ m else 0

theorem tpow_of_nonpos {m : ℕ} {x : ℝ} (h : x ≤ 0) : tpow m x = 0 := if_neg h.not_gt

theorem tpow_of_pos {m : ℕ} {x : ℝ} (h : 0 < x) : tpow m x = x ^ m := if_pos h

theorem tpow_succ_of_nonneg {m : ℕ} {x : ℝ} (h : 0 ≤ x) : tpow (m + 1) x = x ^ (m + 1) := by
  rcases h.eq_or_lt with rfl | h
  · simp [tpow]
  · exact tpow_of_pos h

theorem tpow_mono (m : ℕ) : Monotone (tpow m) := by
  intro a b h
  unfold tpow
  split_ifs with h1 h2 h2
  · exact pow_le_pow_left₀ h1.le h m
  · exact absurd (h1.trans_le h) h2
  · positivity
  · rfl

theorem continuous_tpow_succ (m : ℕ) : Continuous (tpow (m + 1)) := by
  have : tpow (m + 1) = fun x => (max x 0) ^ (m + 1) := by
    ext x
    rcases le_total x 0 with h | h
    · simp [tpow_of_nonpos h, h]
    · simp [tpow_succ_of_nonneg h, h]
  rw [this]
  fun_prop

theorem hasDerivAt_tpow_succ (m : ℕ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (tpow (m + 1)) (((m : ℝ) + 1) * tpow m x) x := by
  rcases lt_or_gt_of_ne hx with h | h
  · rw [tpow_of_nonpos h.le, mul_zero]
    refine (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds h] with t ht using tpow_of_nonpos (le_of_lt ht)
  · rw [tpow_of_pos h]
    have := hasDerivAt_pow (m + 1) x
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at this
    refine this.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds h] with t ht using tpow_of_pos ht

/-- The spline `∑_{j<k} c_j (x - y_j)_+^m`. -/
noncomputable def spl (m k : ℕ) (c y : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ j ∈ range k, c j * tpow m (x - y j)

theorem spl_intervalIntegrable (m k : ℕ) (c y : ℕ → ℝ) (a b : ℝ) :
    IntervalIntegrable (spl m k c y) MeasureTheory.volume a b := by
  have h : spl m k c y = ∑ j ∈ range k, fun x => c j * tpow m (x - y j) := by
    funext x
    simp [spl]
  rw [h]
  exact IntervalIntegrable.sum _ fun j _ => (((tpow_mono m).comp
    (fun u v h => sub_le_sub_right h (y j))).intervalIntegrable).const_mul (c j)

theorem spl_sub (m k : ℕ) (c y : ℕ → ℝ) (a b : ℝ) :
    spl (m + 1) k c y b - spl (m + 1) k c y a = ∫ x in a..b, ((m : ℝ) + 1) * spl m k c y x := by
  symm
  refine MeasureTheory.integral_eq_of_hasDerivAt_off_countable (spl (m + 1) k c y) _
    (s := ((range k).image y : Finset ℝ)) (Finset.countable_toSet _) ?_ ?_ ?_
  · apply Continuous.continuousOn
    unfold spl
    exact continuous_finsetSum _ fun j _ =>
      continuous_const.mul ((continuous_tpow_succ m).comp (by fun_prop))
  · intro x hx
    have hx' : ∀ j ∈ range k, x - y j ≠ 0 := by
      intro j hj h0
      apply hx.2
      simp only [coe_image, Set.mem_image, mem_coe]
      exact ⟨j, hj, by linarith⟩
    unfold spl
    rw [mul_sum]
    have := HasDerivAt.fun_sum (u := range k) (A := fun j t => c j * tpow (m + 1) (t - y j))
      (A' := fun j => ((m : ℝ) + 1) * (c j * tpow m (x - y j))) (x := x) ?_
    · exact this
    · intro j hj
      have h1 := (hasDerivAt_tpow_succ m (hx' j hj)).comp_sub_const x (y j)
      exact (h1.const_mul (c j)).congr_deriv (by ring)
  · exact (spl_intervalIntegrable m k c y a b).const_mul _

/-- Rolle step: an increment of the spline of degree `m + 1` forces a value of that sign in
degree `m`. -/
theorem exists_sign (m k : ℕ) (c y : ℕ → ℝ) {a b σ : ℝ} (hab : a < b)
    (h : 0 < σ * (spl (m + 1) k c y b - spl (m + 1) k c y a)) :
    ∃ x ∈ Set.Ioo a b, 0 < σ * spl m k c y x := by
  by_contra! hcon
  have hint := spl_intervalIntegrable m k c y a b
  rw [spl_sub, ← intervalIntegral.integral_const_mul] at h
  have h2 : ∫ x in a..b, σ * (((m : ℝ) + 1) * spl m k c y x) ≤ ∫ x in a..b, (0 : ℝ) := by
    apply intervalIntegral.integral_mono_on_of_le_Ioo hab.le
    · exact (hint.const_mul _).const_mul _
    · simp
    · intro x hx
      have := hcon x hx
      have hm : (0 : ℝ) < m + 1 := by positivity
      nlinarith
  rw [intervalIntegral.integral_zero] at h2
  linarith

/-- `g` takes strictly alternating signs at some `L` increasing points. -/
def Alt (g : ℝ → ℝ) (L : ℕ) : Prop :=
  ∃ (x : ℕ → ℝ) (σ : ℝ), (∀ i, i + 1 < L → x i < x (i + 1)) ∧
    ∀ i < L, 0 < σ * (-1) ^ i * g (x i)

theorem alt_of_increments {m k : ℕ} {c y : ℕ → ℝ} (a : ℕ → ℝ) (σ : ℝ) (L : ℕ)
    (ha : ∀ i < L, a i < a (i + 1))
    (hs : ∀ i < L, 0 < σ * (-1) ^ i * (spl (m + 1) k c y (a (i + 1)) - spl (m + 1) k c y (a i))) :
    Alt (spl m k c y) L := by
  have : ∀ i, i < L → ∃ x, x ∈ Set.Ioo (a i) (a (i + 1)) ∧ 0 < σ * (-1) ^ i * spl m k c y x :=
    fun i hi => exists_sign m k c y (ha i hi) (hs i hi)
  choose! ξ hξ using this
  exact ⟨ξ, σ, fun i hi => (hξ i (by omega)).1.2.trans (hξ (i + 1) hi).1.1, fun i hi => (hξ i hi).2⟩

theorem exists_left (k : ℕ) (y : ℕ → ℝ) (t : ℝ) : ∃ w < t, ∀ j ∈ range k, w ≤ y j := by
  obtain ⟨l, hl⟩ := ((range k).image y).bddBelow
  refine ⟨min l (t - 1), by linarith [min_le_right l (t - 1)], fun j hj => ?_⟩
  exact (min_le_left _ _).trans (hl (by simpa using ⟨j, by simpa using hj, rfl⟩))

theorem spl_left {m k : ℕ} {c y : ℕ → ℝ} {w : ℝ} (h : ∀ j ∈ range k, w ≤ y j) :
    spl m k c y w = 0 :=
  sum_eq_zero fun j hj => by rw [tpow_of_nonpos (by linarith [h j hj]), mul_zero]

theorem alt_down {m k : ℕ} {c y : ℕ → ℝ} {L : ℕ} (h : Alt (spl (m + 1) k c y) L) :
    Alt (spl m k c y) L := by
  obtain ⟨x, σ, hx, hs⟩ := h
  obtain ⟨w, hw, hwy⟩ := exists_left k y (x 0)
  refine alt_of_increments (fun i => if i = 0 then w else x (i - 1)) σ L ?_ ?_
  · rintro (_ | i) hi
    · simpa using hw
    · simpa using hx i hi
  · rintro (_ | i) hi
    · simpa [spl_left hwy] using hs 0 hi
    · have h1 := hs (i + 1) hi
      have h2 := hs i (by omega)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
      rw [pow_succ] at h1 ⊢
      nlinarith

theorem alt_down_right {m k : ℕ} {c y : ℕ → ℝ} {L : ℕ} {Y : ℝ}
    (hY : ∀ x, Y ≤ x → spl (m + 1) k c y x = 0) (h : Alt (spl (m + 1) k c y) (L + 1)) :
    Alt (spl m k c y) (L + 2) := by
  obtain ⟨x, σ, hx, hs⟩ := h
  obtain ⟨w, hw, hwy⟩ := exists_left k y (x 0)
  refine alt_of_increments
    (fun i => if i = 0 then w else if i ≤ L + 1 then x (i - 1) else max Y (x L + 1)) σ (L + 2) ?_ ?_
  · rintro (_ | i) hi
    · simpa using hw
    · rcases Nat.lt_or_ge i L with h | h
      · have h1 : i + 1 ≤ L + 1 := by omega
        have h2 : i + 1 + 1 ≤ L + 1 := by omega
        simpa [h1, h2] using hx i (by omega)
      · obtain rfl : i = L := by omega
        simp
  · rintro (_ | i) hi
    · simpa [spl_left hwy] using hs 0 (by omega)
    · rcases Nat.lt_or_ge i L with h | h
      · have h1 : i + 1 ≤ L + 1 := by omega
        have h2 : i + 1 + 1 ≤ L + 1 := by omega
        have h3 := hs (i + 1) (by omega)
        have h4 := hs i (by omega)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel,
          h1, h2, if_true]
        rw [pow_succ] at h3 ⊢
        nlinarith
      · obtain rfl : i = L := by omega
        have h4 := hs i (by omega)
        have h5 := hY (max Y (x i + 1)) (le_max_left _ _)
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel,
          le_refl, if_true, show ¬ (i + 1 + 1 ≤ i + 1) by omega, h5]
        rw [pow_succ]
        nlinarith

/-- Between consecutive zeros with a nonzero value in between, the lower-degree spline takes both
signs, so `n + 1` zeros give `n + 1` alternations. -/
theorem alt_of_zeros {m k : ℕ} {c y : ℕ → ℝ} (w : ℕ → ℝ) (n : ℕ)
    (hz : ∀ i ≤ n + 1, spl (m + 1) k c y (w i) = 0)
    (hne : ∀ i ≤ n, ∃ x ∈ Set.Ioo (w i) (w (i + 1)), spl (m + 1) k c y x ≠ 0) :
    Alt (spl m k c y) (n + 2) := by
  have both : ∀ i ≤ n, ∃ p σ : ℝ, σ ≠ 0 ∧
      (∃ ξ ∈ Set.Ioo (w i) p, 0 < σ * spl m k c y ξ) ∧
      (∃ ξ ∈ Set.Ioo p (w (i + 1)), 0 < -σ * spl m k c y ξ) := by
    intro i hi
    obtain ⟨p, hp, h0⟩ := hne i hi
    refine ⟨p, spl (m + 1) k c y p, h0, exists_sign m k c y hp.1 ?_, exists_sign m k c y hp.2 ?_⟩
    · rw [hz i (by omega), sub_zero]; exact mul_self_pos.2 h0
    · rw [hz (i + 1) (by omega)]
      have : 0 < spl (m + 1) k c y p * spl (m + 1) k c y p := mul_self_pos.2 h0
      linarith
  have hboth : ∀ i ≤ n, ∀ τ : ℝ, τ ≠ 0 → ∃ ξ ∈ Set.Ioo (w i) (w (i + 1)),
      0 < τ * spl m k c y ξ := by
    intro i hi τ hτ
    obtain ⟨p, σ, hσ, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := both i hi
    have hp1 : w i < p := ha.1.trans ha.2
    have hp2 : p < w (i + 1) := hb.1.trans hb.2
    rcases lt_or_gt_of_ne (mul_ne_zero hτ hσ) with h | h
    · refine ⟨b, ⟨hp1.trans hb.1, hb.2⟩, ?_⟩
      by_contra hc
      rcases lt_or_gt_of_ne hτ with ht | ht <;> rcases lt_or_gt_of_ne hσ with hs | hs <;>
        nlinarith
    · refine ⟨a, ⟨ha.1, ha.2.trans hp2⟩, ?_⟩
      by_contra hc
      rcases lt_or_gt_of_ne hτ with ht | ht <;> rcases lt_or_gt_of_ne hσ with hs | hs <;>
        nlinarith
  suffices h : ∀ N ≤ n, ∃ (x : ℕ → ℝ) (σ : ℝ), (∀ i, i + 1 < N + 2 → x i < x (i + 1)) ∧
      (∀ i < N + 2, 0 < σ * (-1) ^ i * spl m k c y (x i)) ∧ x (N + 1) < w (N + 1) by
    obtain ⟨x, σ, h1, h2, -⟩ := h n le_rfl
    exact ⟨x, σ, h1, h2⟩
  intro N
  induction N with
  | zero =>
    intro _
    obtain ⟨p, σ, hσ, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := both 0 (by omega)
    refine ⟨fun i => if i = 0 then a else b, σ, ?_, ?_, by simpa using hb.2⟩
    · intro i hi
      obtain rfl : i = 0 := by omega
      simpa using ha.2.trans hb.1
    · intro i hi
      interval_cases i
      · simpa using ha'
      · simpa using hb'
  | succ N ih =>
    intro hN
    obtain ⟨x, σ, h1, h2, h3⟩ := ih (by omega)
    have hσ : σ ≠ 0 := by
      rintro rfl
      simpa using h2 0 (by omega)
    obtain ⟨ξ, hξ, hξ'⟩ := hboth (N + 1) hN (σ * (-1) ^ (N + 2)) (by positivity)
    refine ⟨fun i => if i = N + 2 then ξ else x i, σ, ?_, ?_, by simpa using hξ.2⟩
    · intro i hi
      rcases Nat.lt_or_ge i (N + 1) with h | h
      · simpa [show i ≠ N + 2 by omega, show i ≠ N + 1 by omega] using h1 i (by omega)
      · obtain rfl : i = N + 1 := by omega
        simpa using h3.trans hξ.1
    · intro i hi
      by_cases h : i = N + 2
      · subst h; simpa using hξ'
      · simpa [h] using h2 i (by omega)

theorem spl_zero (k : ℕ) (c y : ℕ → ℝ) (x : ℝ) :
    spl 0 k c y x = ∑ j ∈ (range k).filter (fun j => y j < x), c j := by
  rw [sum_filter]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : y j < x
  · simp [h, tpow_of_pos (m := 0) (sub_pos.2 h)]
  · simp [h, tpow_of_nonpos (m := 0) (sub_nonpos.2 (not_lt.1 h))]

/-- A step function with `k` steps alternates at most `k` times. -/
theorem alt_zero_le {k : ℕ} {c y : ℕ → ℝ} {L : ℕ} (h : Alt (spl 0 k c y) (L + 1)) :
    L + 1 ≤ k ∧ (∑ j ∈ range k, c j = 0 → L + 2 ≤ k) := by
  obtain ⟨x, σ, hx, hs⟩ := h
  set S : ℕ → Finset ℕ := fun i => (range k).filter (fun j => y j < x i) with hS
  have hv : ∀ i, spl 0 k c y (x i) = ∑ j ∈ S i, c j := fun i => spl_zero k c y (x i)
  have key : ∀ i < L + 1, i + 1 ≤ (S i).card := by
    intro i
    induction i with
    | zero =>
      intro hi
      rw [Nat.succ_le_iff, card_pos, nonempty_iff_ne_empty]
      intro h0
      have := hs 0 hi
      rw [hv, h0] at this
      simp at this
    | succ i ih =>
      intro hi
      have h1 := ih (by omega)
      have hsub : S i ⊆ S (i + 1) := by
        intro j hj
        simp only [hS, mem_filter] at hj ⊢
        exact ⟨hj.1, hj.2.trans (hx i hi)⟩
      have hne : S i ≠ S (i + 1) := by
        intro he
        have h2 := hs i (by omega)
        have h3 := hs (i + 1) hi
        rw [hv, ← he, ← hv, pow_succ] at h3
        nlinarith
      have := card_lt_card (hsub.ssubset_of_ne hne)
      omega
  have hle : (S L).card ≤ k := (card_filter_le _ _).trans (by simp)
  have hL := key L (by omega)
  refine ⟨by omega, fun h0 => ?_⟩
  by_contra hcon
  have hfull : S L = range k := eq_of_subset_of_card_le (filter_subset _ _) (by simp; omega)
  have := hs L (by omega)
  rw [hv, hfull, h0] at this
  simp at this

/-- The polynomial that the spline agrees with to the right of its first `b` knots. -/
noncomputable def piece (m b : ℕ) (c y : ℕ → ℝ) : ℝ[X] :=
  ∑ j ∈ range b, C (c j) * (X - C (y j)) ^ m

theorem eval_piece (m b : ℕ) (c y : ℕ → ℝ) (x : ℝ) :
    (piece m b c y).eval x = ∑ j ∈ range b, c j * (x - y j) ^ m := by
  simp [piece, eval_finsetSum]

theorem piece_down {m b : ℕ} {c y : ℕ → ℝ} (h : piece (m + 1) b c y = 0) : piece m b c y = 0 := by
  have h1 := congrArg derivative h
  have h2 : derivative (piece (m + 1) b c y) = C ((m : ℝ) + 1) * piece m b c y := by
    unfold piece
    rw [derivative_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [derivative_C_mul, derivative_X_sub_C_pow]
    simp
    ring
  rw [h2, derivative_zero] at h1
  exact (mul_eq_zero.1 h1).resolve_left (C_ne_zero.2 (by positivity))

theorem spl_right {m k : ℕ} {c y : ℕ → ℝ} {x : ℝ} (h : ∀ j < k, y j ≤ x) :
    spl (m + 1) k c y x = (piece (m + 1) k c y).eval x := by
  rw [eval_piece]
  exact sum_congr rfl fun j hj => by
    rw [tpow_succ_of_nonneg (sub_nonneg.2 (h j (mem_range.1 hj)))]

/-- The knots at most `s` are an initial segment. -/
theorem exists_split {k : ℕ} {y : ℕ → ℝ} (hy : ∀ i j, i < j → j < k → y i < y j) (s : ℝ) :
    ∃ b ≤ k, (∀ j < b, y j ≤ s) ∧ ∀ j < k, b ≤ j → s < y j := by
  by_cases h : ∃ j, j < k ∧ s < y j
  · classical
    refine ⟨Nat.find h, (Nat.find_spec h).1.le, fun j hj => ?_, fun j hj hbj => ?_⟩
    · by_contra hc
      exact Nat.find_min h hj ⟨hj.trans (Nat.find_spec h).1, not_le.1 hc⟩
    · rcases hbj.eq_or_lt with h' | h'
      · rw [← h']; exact (Nat.find_spec h).2
      · exact (Nat.find_spec h).2.trans (hy _ _ h' hj)
  · push Not at h
    exact ⟨k, le_rfl, h, fun j hj hk => absurd hj (by omega)⟩

theorem exists_ne_zero {m k : ℕ} {c y : ℕ → ℝ} (hk : 0 < k)
    (hy : ∀ i j, i < j → j < k → y i < y j)
    (hp : ∀ b, 1 ≤ b → b < k → piece (m + 1) b c y ≠ 0) {s t : ℝ} (hst : s < t) (h0 : y 0 ≤ s)
    (hs : s < y (k - 1) ∨ piece (m + 1) k c y ≠ 0) :
    ∃ x ∈ Set.Ioo s t, spl (m + 1) k c y x ≠ 0 := by
  by_contra! hcon
  obtain ⟨b, hbk, hb1, hb2⟩ := exists_split hy s
  have hb0 : 1 ≤ b := by
    by_contra hc
    exact absurd (hb2 0 hk (by omega)) (not_lt.2 h0)
  have hpb : piece (m + 1) b c y ≠ 0 := by
    rcases hbk.lt_or_eq with h | h
    · exact hp b hb0 h
    · rcases hs with hs | hs
      · exact absurd (hb1 (k - 1) (by omega)) (not_le.2 hs)
      · rwa [h]
  apply hpb
  have hev : ∀ᶠ x in nhdsWithin s (Set.Ioi s), (piece (m + 1) b c y).IsRoot x := by
    have h1 : ∀ᶠ x in nhdsWithin s (Set.Ioi s), ∀ j ∈ range k, b ≤ j → x < y j := by
      rw [Filter.eventually_all_finset]
      intro j hj
      by_cases hbj : b ≤ j
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (hb2 j (mem_range.1 hj) hbj))]
          with x hx _ using hx
      · exact Filter.Eventually.of_forall fun x h => absurd h hbj
    filter_upwards [h1, Ioo_mem_nhdsGT hst] with x hx hxst
    rw [IsRoot, eval_piece, ← hcon x hxst, spl]
    refine sum_subset_zero_on_sdiff (range_mono hbk) ?_ ?_
    · intro j hj
      simp only [mem_sdiff, mem_range, not_lt] at hj
      rw [tpow_of_nonpos (by linarith [hx j (mem_range.2 hj.1) hj.2]), mul_zero]
    · intro j hj
      rw [tpow_of_pos (by linarith [hb1 j (mem_range.1 hj), hxst.1])]
  obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hev
  exact eq_zero_of_infinite_isRoot _ ((Set.Ioo_infinite hu).mono hsub)

theorem alt_down_all {m k : ℕ} {c y : ℕ → ℝ} {L : ℕ} (h : Alt (spl m k c y) L) :
    Alt (spl 0 k c y) L := by
  induction m with
  | zero => exact h
  | succ m ih => exact ih (alt_down h)

theorem alt_down_right_all {m k : ℕ} {c y : ℕ → ℝ} {Y : ℝ} (hY : ∀ j < k, y j ≤ Y) :
    ∀ {L : ℕ}, piece m k c y = 0 → Alt (spl m k c y) (L + 1) →
      Alt (spl 0 k c y) (L + 1 + m) ∧ ∑ j ∈ range k, c j = 0 := by
  induction m with
  | zero =>
    intro L hp h
    refine ⟨h, ?_⟩
    have := eval_piece 0 k c y 0
    rw [hp, eval_zero] at this
    simpa using this.symm
  | succ m ih =>
    intro L hp h
    have h1 := alt_down_right (Y := Y) (fun x hx => by
      rw [spl_right fun j hj => (hY j hj).trans hx, hp, eval_zero]) h
    have h2 := ih (L := L + 1) (piece_down hp) h1
    rwa [show L + 1 + (m + 1) = L + 1 + 1 + m by ring]

/-- Linear independence form of the nonvanishing theorem. -/
theorem spl_eq_zero (m : ℕ) : ∀ (k : ℕ) (y z c : ℕ → ℝ),
    (∀ i j, i < j → j < k → y i < y j) → (∀ i j, i < j → j < k → z i < z j) →
    (∀ s < k, y s < z s) → (∀ s, s + m + 1 < k → z s < y (s + m + 1)) →
    (∀ s < k, spl m k c y (z s) = 0) → ∀ j < k, c j = 0 := by
  rcases m with _ | m
  · intro k y z c hy _ hyz hzy h j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj
      have := h j hj
      rw [spl, sum_eq_single j] at this
      · rwa [tpow_of_pos (sub_pos.2 (hyz j hj)), pow_zero, mul_one] at this
      · intro i hi hij
        rcases lt_or_gt_of_ne hij with h' | h'
        · rw [ih i h' (by omega), zero_mul]
        · have h1 := hzy j (by simp at hi; omega)
          have h2 : y (j + 0 + 1) ≤ y i := by
            rcases (show j + 0 + 1 ≤ i by omega).eq_or_lt with h3 | h3
            · rw [h3]
            · exact (hy _ _ h3 (by simpa using hi)).le
          rw [tpow_of_nonpos (by linarith), mul_zero]
      · intro hn
        exact absurd (mem_range.2 hj) hn
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro y z c hy hz hyz hzy h
  by_cases hb : ∃ b, 1 ≤ b ∧ b < k ∧ piece (m + 1) b c y = 0
  · obtain ⟨b, hb1, hbk, hb⟩ := hb
    have hleft : ∀ j < b, c j = 0 := by
      refine ih b hbk y z c (fun i j hij hj => hy i j hij (by omega))
        (fun i j hij hj => hz i j hij (by omega)) (fun s hs => hyz s (by omega))
        (fun s hs => hzy s (by omega)) fun s hs => ?_
      rcases le_or_gt (z s) (y b) with h1 | h1
      · rw [← h s (by omega)]
        refine sum_subset_zero_on_sdiff (range_mono hbk.le) ?_ fun _ _ => rfl
        intro j hj
        simp only [mem_sdiff, mem_range, not_lt] at hj
        have : y b ≤ y j := by
          rcases hj.2.eq_or_lt with h3 | h3
          · rw [h3]
          · exact (hy _ _ h3 hj.1).le
        rw [tpow_of_nonpos (by linarith), mul_zero]
      · rw [spl_right, hb, eval_zero]
        exact fun j hj => ((hy j b hj hbk).trans h1).le
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_lt hbk
    have hright := ih (k' + 1) (by omega) (fun i => y (b + i)) (fun i => z (b + i))
      (fun i => c (b + i)) (fun i j hij hj => hy _ _ (by omega) (by omega))
      (fun i j hij hj => hz _ _ (by omega) (by omega)) (fun s hs => hyz _ (by omega))
      (fun s hs => by simpa only [add_assoc] using hzy (b + s) (by omega)) (fun s hs => by
        have := h (b + s) (by omega)
        rw [spl, add_assoc, sum_range_add, sum_eq_zero, zero_add] at this
        · exact this
        · intro j hj
          rw [hleft j (mem_range.1 hj), zero_mul])
    intro j hj
    rcases Nat.lt_or_ge j b with h1 | h1
    · exact hleft j h1
    · have := hright (j - b) (by omega)
      simpa [Nat.add_sub_cancel' h1] using this
  · have hp : ∀ b, 1 ≤ b → b < k → piece (m + 1) b c y ≠ 0 :=
      fun b h1 h2 h3 => hb ⟨b, h1, h2, h3⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · intro j hj; omega
    have hy0 : ∀ j < k, y 0 ≤ y j := fun j hj => by
      rcases Nat.eq_zero_or_pos j with rfl | h0
      · rfl
      · exact (hy 0 j h0 hj).le
    have hfy0 : spl (m + 1) k c y (y 0) = 0 := spl_left fun j hj => hy0 j (mem_range.1 hj)
    by_cases hP : piece (m + 1) k c y = 0
    · rcases (show k = 1 ∨ 2 ≤ k by omega) with rfl | hk2
      · intro j hj
        obtain rfl : j = 0 := by omega
        have h1 := h 0 hj
        rw [spl, sum_range_one, tpow_of_pos (sub_pos.2 (hyz 0 hj))] at h1
        exact (mul_eq_zero.1 h1).resolve_right (pow_ne_zero _ (sub_pos.2 (hyz 0 hj)).ne')
      exfalso
      have hylast : ∀ j < k, y j ≤ y (k - 1) := fun j hj => by
        rcases (show j ≤ k - 1 by omega).eq_or_lt with h0 | h0
        · rw [h0]
        · exact (hy _ _ h0 (by omega)).le
      set n := k - (m + 2) with hn
      have hw : ∀ i ≤ n, (if i = 0 then y 0 else z (i - 1)) < y (k - 1) := by
        rintro (_ | i) hi
        · simpa using hy 0 (k - 1) (by omega) (by omega)
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
          refine (hzy i (by omega)).trans_le (hylast _ (by omega))
      have halt : Alt (spl m k c y) (n + 2) := by
        refine alt_of_zeros
          (fun i => if i ≤ n then (if i = 0 then y 0 else z (i - 1)) else y (k - 1)) n ?_ ?_
        · intro i hi
          by_cases h1 : i ≤ n
          · rcases i with _ | i
            · simpa using hfy0
            · simpa [h1] using h i (by omega)
          · simp only [h1, if_false]
            rw [spl_right hylast, hP, eval_zero]
        · intro i hi
          have hlt : (if i = 0 then y 0 else z (i - 1)) < y (k - 1) := hw i hi
          apply exists_ne_zero hk hy hp
          · by_cases h1 : i + 1 ≤ n
            · rcases i with _ | i
              · simpa [h1] using hyz 0 hk
              · simpa [h1, hi] using hz i (i + 1) (by omega) (by omega)
            · simpa only [hi, h1, if_true, if_false] using hlt
          · rcases i with _ | i
            · simp
            · simpa [hi] using (hy0 i (by omega)).trans (hyz i (by omega)).le
          · left
            simpa only [hi, if_true] using hlt
      obtain ⟨h1, h2⟩ := alt_down_right_all (L := n + 1) hylast (piece_down hP) halt
      rw [show n + 1 + 1 + m = (n + 1 + m) + 1 by ring] at h1
      have := (alt_zero_le h1).2 h2
      omega
    · exfalso
      have halt : Alt (spl m k c y) (k - 1 + 2) := by
        refine alt_of_zeros (fun i => if i = 0 then y 0 else z (i - 1)) (k - 1) ?_ ?_
        · rintro (_ | i) hi
          · simpa using hfy0
          · simpa using h i (by omega)
        · intro i hi
          apply exists_ne_zero hk hy hp _ _ (Or.inr hP)
          · rcases i with _ | i
            · simpa using hyz 0 hk
            · simpa using hz i (i + 1) (by omega) (by omega)
          · rcases i with _ | i
            · simp
            · simpa using (hy0 i (by omega)).trans (hyz i (by omega)).le
      have := (alt_zero_le (alt_down_all halt)).1
      omega

/-- **Schoenberg--Whitney, nonvanishing part.** For strictly increasing `y` and `z` with
`y s < z s` for all `s` and `z s < y (s + m + 1)` whenever `s + m + 1 < k`, the truncated-power
determinant `det ((z s - y j)_+^m)` is nonzero. -/
theorem det_tpow_ne_zero (m k : ℕ) (y z : Fin k → ℝ) (hy : StrictMono y) (hz : StrictMono z)
    (hyz : ∀ s, y s < z s) (hzy : ∀ s t : Fin k, (t : ℕ) = s + m + 1 → z s < y t) :
    (Matrix.of fun s j => tpow m (z s - y j)).det ≠ 0 := by
  intro hdet
  obtain ⟨v, hv, hmul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  apply hv
  let e : (Fin k → ℝ) → ℕ → ℝ := fun f i => if h : i < k then f ⟨i, h⟩ else 0
  have he : ∀ f i (h : i < k), e f i = f ⟨i, h⟩ := fun f i h => dif_pos h
  have := spl_eq_zero m k (e y) (e z) (e v)
    (fun i j hij hj => by rw [he _ _ hj, he _ _ (hij.trans hj)]; exact hy hij)
    (fun i j hij hj => by rw [he _ _ hj, he _ _ (hij.trans hj)]; exact hz hij)
    (fun s hs => by rw [he _ _ hs, he _ _ hs]; exact hyz _)
    (fun s hs => by rw [he _ _ hs, he _ _ (by omega)]; exact hzy _ _ rfl)
    (fun s hs => by
      have h1 := congrFun hmul ⟨s, hs⟩
      rw [spl, ← Fin.sum_univ_eq_sum_range (fun j => e v j * tpow m (e z s - e y j)) k]
      simp only [he _ _ hs, he _ _ (Fin.is_lt _)]
      simpa [Matrix.mulVec, dotProduct, mul_comm] using h1)
  ext i
  simpa [he _ _ i.is_lt] using this i i.is_lt

end LatticeDisk.Ferrers
