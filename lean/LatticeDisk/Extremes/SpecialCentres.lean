import LatticeDisk.Extremes.Concavity

/-!
# Exact ranks at special centres and real radii

Proves:
- `prop:real-radius` (`eRank_disk_origin_real`, `disk_quarter_eq_zero_of_lt`, `eRank_disk_quarter_real`)
- `prop:uniform` (`eRank_disk_origin`, `eRank_disk_quarter`, `eRank_disk_half`)
- `prop:zero-half` (`eRank_disk_zero_half`, `eRank_disk_zero_half_round`, and comparison with `(1/2, 1/2)`)
- `rem:kulpa` (`kulpa_floor_sqrt`, `kulpa_floor_two_alpha`, `kulpa_diag_steps_div_four`)
- `rem:additive-id` (`eRank_disk_additive_identity`)
- Example `D_5(0,0)` (`eRank_disk_five_origin`, `support_five_origin_row_card`)
- `tab:headline` (`tab_headline_5`, `tab_headline_10`, `tab_headline_100`, `tab_headline_1000`, and ratios)
- `obs:noninteger` named radii (`quarter_not_max_at_1_1`, `quarter_not_max_at_2_2`)
-/

namespace LatticeDisk

section FoldedSpecial

lemma folded_zero : folded (0 : ℝ) = Set.range (fun i : ℕ => (i : ℝ) + 0) := by
  ext x
  simp only [folded, Set.mem_range, sub_zero, add_zero]
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨z.natAbs, ?_⟩
    rcases Int.natAbs_eq z with hz | hz
    · conv_lhs => rw [hz]
      simp
    · conv_lhs => rw [hz]
      simp
  · rintro ⟨n, rfl⟩
    exact ⟨(n : ℤ), by simp⟩

lemma folded_half : folded (1 / 2 : ℝ) = Set.range (fun i : ℕ => (i : ℝ) + 1 / 2) := by
  ext x
  simp only [folded, Set.mem_range]
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : 1 ≤ z
    · refine ⟨(z - 1).toNat, ?_⟩
      have h1 : ((z - 1).toNat : ℝ) = (z : ℝ) - 1 := by
        have : 0 ≤ z - 1 := by omega
        exact_mod_cast Int.toNat_of_nonneg this
      rw [h1, abs_of_nonneg (by
        have : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
        linarith)]
      ring
    · refine ⟨(-z).toNat, ?_⟩
      have h0 : z ≤ 0 := by omega
      have h1 : ((-z).toNat : ℝ) = -(z : ℝ) := by
        have : 0 ≤ -z := by omega
        exact_mod_cast Int.toNat_of_nonneg this
      rw [h1, abs_of_nonpos (by
        have : (z : ℝ) ≤ 0 := by exact_mod_cast h0
        linarith)]
      ring
  · rintro ⟨n, rfl⟩
    exact ⟨-(n : ℤ), by
      rw [Int.cast_neg, Int.cast_natCast, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])]
      ring⟩

lemma two_mul_image_folded_quarter :
    (fun x : ℝ => 2 * x) '' folded (1 / 4 : ℝ) = Set.range (fun i : ℕ => (i : ℝ) + 1 / 2) := by
  ext y
  simp only [Set.mem_image, folded, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    by_cases hz : 1 ≤ z
    · refine ⟨2 * (z - 1).toNat + 1, ?_⟩
      have h1 : ((z - 1).toNat : ℝ) = (z : ℝ) - 1 := by
        have : 0 ≤ z - 1 := by omega
        exact_mod_cast Int.toNat_of_nonneg this
      have hz' : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
      rw [abs_of_nonneg (by linarith)]
      push_cast
      rw [h1]; ring
    · refine ⟨2 * (-z).toNat, ?_⟩
      have h0 : z ≤ 0 := by omega
      have h1 : ((-z).toNat : ℝ) = -(z : ℝ) := by
        have : 0 ≤ -z := by omega
        exact_mod_cast Int.toNat_of_nonneg this
      have hz' : (z : ℝ) ≤ 0 := by exact_mod_cast h0
      rw [abs_of_nonpos (by linarith)]
      push_cast
      rw [h1]; ring
  · rintro ⟨n, rfl⟩
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨|(-(k : ℤ) : ℝ) - 1 / 4|, ⟨-(k : ℤ), by push_cast; rfl⟩, ?_⟩
      rw [Int.cast_natCast, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      push_cast; ring
    · refine ⟨|((k + 1 : ℤ) : ℝ) - 1 / 4|, ⟨(k + 1 : ℤ), by push_cast; rfl⟩, ?_⟩
      rw [abs_of_nonneg (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])]
      push_cast; ring

lemma quarterDisk_origin_eq (ρ : ℝ) :
    quarterDisk ρ 0 0 = gridQuarter 0 0 (ρ ^ 2) := by
  ext ⟨x, y⟩
  simp only [quarterDisk, gridQuarter, folded_zero, Set.mem_ofPred_eq, Set.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, h⟩
    exact ⟨i, j, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨i, j, ⟨rfl, rfl⟩, h⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, h⟩

lemma quarterDisk_half_eq (ρ : ℝ) :
    quarterDisk ρ (1 / 2) (1 / 2) = gridQuarter (1 / 2) (1 / 2) (ρ ^ 2) := by
  ext ⟨x, y⟩
  simp only [quarterDisk, gridQuarter, folded_half, Set.mem_ofPred_eq, Set.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, h⟩
    exact ⟨i, j, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨i, j, ⟨rfl, rfl⟩, h⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, h⟩

lemma quarterDisk_zero_half_eq (ρ : ℝ) :
    quarterDisk ρ 0 (1 / 2) = gridQuarter 0 (1 / 2) (ρ ^ 2) := by
  ext ⟨x, y⟩
  simp only [quarterDisk, gridQuarter, folded_zero, folded_half, Set.mem_ofPred_eq, Set.mem_range,
    Prod.mk.injEq]
  constructor
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩, h⟩
    exact ⟨i, j, ⟨rfl, rfl⟩, h⟩
  · rintro ⟨i, j, ⟨rfl, rfl⟩, h⟩
    exact ⟨⟨i, rfl⟩, ⟨j, rfl⟩, h⟩

lemma quarterDisk_quarter_scale (ρ : ℝ) :
    (fun q : ℝ × ℝ => (2 * q.1, 2 * q.2)) '' quarterDisk ρ (1 / 4) (1 / 4) =
      gridQuarter (1 / 2) (1 / 2) (4 * ρ ^ 2) := by
  ext ⟨x, y⟩
  simp only [Set.mem_image, quarterDisk, gridQuarter, Set.mem_ofPred_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨x₀, y₀⟩, ⟨hx₀, hy₀, hle⟩, rfl, rfl⟩
    have hx' : 2 * x₀ ∈ Set.range (fun i : ℕ => (i : ℝ) + 1 / 2) := by
      rw [← two_mul_image_folded_quarter]; exact ⟨x₀, hx₀, rfl⟩
    have hy' : 2 * y₀ ∈ Set.range (fun i : ℕ => (i : ℝ) + 1 / 2) := by
      rw [← two_mul_image_folded_quarter]; exact ⟨y₀, hy₀, rfl⟩
    obtain ⟨i, hi⟩ := hx'
    obtain ⟨j, hj⟩ := hy'
    dsimp only at hi hj
    exact ⟨i, j, ⟨hi.symm, hj.symm⟩, by rw [hi, hj]; nlinarith⟩
  · rintro ⟨i, j, ⟨rfl, rfl⟩, hle⟩
    have hx' : (i : ℝ) + 1 / 2 ∈ (fun t : ℝ => 2 * t) '' folded (1 / 4) := by
      rw [two_mul_image_folded_quarter]; exact ⟨i, rfl⟩
    have hy' : (j : ℝ) + 1 / 2 ∈ (fun t : ℝ => 2 * t) '' folded (1 / 4) := by
      rw [two_mul_image_folded_quarter]; exact ⟨j, rfl⟩
    obtain ⟨x₀, hx₀, hxe⟩ := hx'
    obtain ⟨y₀, hy₀, hye⟩ := hy'
    refine ⟨(x₀, y₀), ⟨hx₀, hy₀, ?_⟩, hxe, hye⟩
    nlinarith

end FoldedSpecial

section RealRadius

variable (F : Type*) [Field F]

/-- `prop:real-radius`(a), matrix equality: `D_ρ(0, 0) = D_{√⌊ρ²⌋}(0, 0)`. -/
theorem disk_origin_eq_sqrt_floor {ρ : ℝ} (hρ : 0 ≤ ρ) :
    disk F ρ 0 0 = disk F (Real.sqrt (⌊ρ ^ 2⌋₊ : ℕ)) 0 0 := by
  ext i j
  have hiff : (i, j) ∈ support ρ 0 0 ↔ (i, j) ∈ support (Real.sqrt (⌊ρ ^ 2⌋₊ : ℕ)) 0 0 := by
    simp only [support, Set.mem_ofPred_eq, sub_zero, Real.sq_sqrt (Nat.cast_nonneg _)]
    have hcast : ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) = (((i.natAbs ^ 2 + j.natAbs ^ 2 : ℕ) : ℝ)) := by
      have hi : (i : ℝ) ^ 2 = (i.natAbs : ℝ) ^ 2 := by
        simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq i).symm
      have hj : (j : ℝ) ^ 2 = (j.natAbs : ℝ) ^ 2 := by
        simpa using congrArg (Int.cast (R := ℝ)) (Int.natAbs_sq j).symm
      push_cast; rw [hi, hj]
    rw [hcast, Nat.cast_le, ← Nat.le_floor_iff (sq_nonneg ρ)]
  by_cases h : (i, j) ∈ support ρ 0 0
  · simp [disk, h, hiff.1 h]
  · simp [disk, h, mt hiff.2 h]

/-- `prop:real-radius`(a), exact rank formula at `(0, 0)` for real radius `ρ ≥ 0`. -/
theorem eRank_disk_origin_real {ρ : ℝ} (hρ : 0 ≤ ρ) :
    (disk F ρ 0 0).eRank =
      ((2 * ⌊Real.sqrt (⌊ρ ^ 2⌋₊ : ℕ)⌋₊ + 1 - ⌊Real.sqrt (2 * (⌊ρ ^ 2⌋₊ : ℕ))⌋₊ : ℕ) : ℕ∞) := by
  rw [disk_origin_eq_sqrt_floor F hρ, eRank_disk, corners, quarterDisk_origin_eq]
  set n := ⌊ρ ^ 2⌋₊
  rw [Real.sq_sqrt (Nat.cast_nonneg n)]
  set L := ⌊Real.sqrt (n : ℝ)⌋₊
  set M := ⌊Real.sqrt (2 * (n : ℝ))⌋₊
  have hL_in : ((L : ℝ) + 0) ^ 2 + (0 : ℝ) ^ 2 ≤ (n : ℝ) := by
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have h1 : (L : ℝ) ≤ Real.sqrt (n : ℝ) := Nat.floor_le (Real.sqrt_nonneg _)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n)]
  have hL_out : (n : ℝ) < ((L + 1 : ℕ) + 0) ^ 2 + (0 : ℝ) ^ 2 := by
    simp only [add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    have h1 : Real.sqrt (n : ℝ) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
    push_cast
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) n), Real.sqrt_nonneg (n : ℝ)]
  have hM_le : ∀ i j : ℕ, ((i : ℝ) + 0) ^ 2 + ((j : ℝ) + 0) ^ 2 ≤ (n : ℝ) → i + j ≤ M := by
    intro i j hij
    simp only [add_zero] at hij
    have hsq : ((i + j : ℕ) : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
      push_cast; nlinarith [sq_nonneg ((i : ℝ) - (j : ℝ))]
    have hle : ((i + j : ℕ) : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (i + j))]
      exact Real.sqrt_le_sqrt hsq
    exact Nat.le_floor hle
  have hM_att : ∃ i j : ℕ, ((i : ℝ) + 0) ^ 2 + ((j : ℝ) + 0) ^ 2 ≤ (n : ℝ) ∧ i + j = M := by
    have hM_sq : (M : ℝ) ^ 2 ≤ 2 * (n : ℝ) := by
      have h1 : (M : ℝ) ≤ Real.sqrt (2 * (n : ℝ)) := Nat.floor_le (Real.sqrt_nonneg _)
      nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (n : ℝ) by positivity)]
    have hM_sq_nat : M ^ 2 ≤ 2 * n := by exact_mod_cast hM_sq
    rcases Nat.even_or_odd M with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k, k, ?_, by omega⟩
      simp only [add_zero]
      have : 2 * k ^ 2 ≤ n := by nlinarith
      have : (k : ℝ) ^ 2 + (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast (show k ^ 2 + k ^ 2 ≤ n by omega)
      exact this
    · refine ⟨k, k + 1, ?_, by omega⟩
      simp only [add_zero]
      have hodd_sq : (2 * k + 1) ^ 2 + 1 ≤ 2 * n := by
        have h1 : (2 * k + 1) ^ 2 ≤ 2 * n := by rw [← hk]; exact hM_sq_nat
        have hmod : (2 * k + 1) ^ 2 % 2 = 1 := by ring_nf; omega
        omega
      have : k ^ 2 + (k + 1) ^ 2 ≤ n := by nlinarith
      exact_mod_cast this
  have hnc := ncard_maximal_gridQuarter (le_refl (0 : ℝ)) (le_refl (0 : ℝ))
    hL_in hL_out (by simpa [add_comm] using hL_in) (by simpa [add_comm] using hL_out) hM_le hM_att
  rw [hnc]
  have h2L : L + L + 1 - M = 2 * L + 1 - M := by omega
  rw [h2L]

/-- `prop:real-radius`(b), empty case: `D_ρ(1/4, 1/4) = 0` when `ρ < 1 / √8`. -/
theorem disk_quarter_eq_zero_of_lt {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1 / Real.sqrt 8) :
    disk F ρ (1 / 4) (1 / 4) = 0 := by
  ext i j
  simp only [disk, Matrix.zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
  intro hmem
  simp only [support, Set.mem_ofPred_eq] at hmem
  have h8 : ρ ^ 2 < 1 / 8 := by
    have hs : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
    have hsq : ρ ^ 2 < (1 / Real.sqrt 8) ^ 2 := by nlinarith
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  have hi : (1 : ℝ) ≤ |(4 * i - 1 : ℤ)| := by
    have : 4 * i - 1 ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs this
  have hj : (1 : ℝ) ≤ |(4 * j - 1 : ℤ)| := by
    have : 4 * j - 1 ≠ 0 := by omega
    exact_mod_cast Int.one_le_abs this
  have hi2 : (1 : ℝ) ≤ (4 * (i : ℝ) - 1) ^ 2 := by
    have : (1 : ℝ) ^ 2 ≤ |(4 * (i : ℝ) - 1)| ^ 2 := by
      have : (1 : ℝ) ≤ |4 * (i : ℝ) - 1| := by exact_mod_cast hi
      nlinarith
    rwa [sq_abs, one_pow] at this
  have hj2 : (1 : ℝ) ≤ (4 * (j : ℝ) - 1) ^ 2 := by
    have : (1 : ℝ) ^ 2 ≤ |(4 * (j : ℝ) - 1)| ^ 2 := by
      have : (1 : ℝ) ≤ |4 * (j : ℝ) - 1| := by exact_mod_cast hj
      nlinarith
    rwa [sq_abs, one_pow] at this
  nlinarith

/-- Existence of `L` and `s_max` in `prop:real-radius`(b). -/
lemma exists_L_quarter {ρ : ℝ} (hρ : 1 / Real.sqrt 8 ≤ ρ) :
    ∃ L : ℕ, IsGreatest {k : ℕ | (2 * (k : ℝ) + 1) ^ 2 + 1 ≤ 16 * ρ ^ 2} L := by
  have h8 : 1 / 8 ≤ ρ ^ 2 := by
    have hs : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
    have h0 : 0 ≤ 1 / Real.sqrt 8 := by positivity
    have hsq : (1 / Real.sqrt 8) ^ 2 ≤ ρ ^ 2 := by nlinarith
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  set S : Set ℕ := {k : ℕ | (2 * (k : ℝ) + 1) ^ 2 + 1 ≤ 16 * ρ ^ 2}
  have hne : S.Nonempty := ⟨0, by simp only [S, Set.mem_ofPred_eq]; norm_num; linarith⟩
  have hbdd : BddAbove S := by
    refine ⟨⌊4 * ρ⌋₊, fun k hk => ?_⟩
    simp only [S, Set.mem_ofPred_eq] at hk
    have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
    exact Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
  exact ⟨sSup S, Nat.sSup_mem hne hbdd, fun k hk => le_csSup hbdd hk⟩

lemma exists_smax_quarter {ρ : ℝ} (hρ : 1 / Real.sqrt 8 ≤ ρ) :
    ∃ smax : ℕ, IsGreatest
      {s : ℕ | 1 ≤ s ∧ (s : ℝ) ^ 2 + (if Even s then (1 : ℝ) else 0) ≤ 8 * ρ ^ 2} smax := by
  have h8 : 1 / 8 ≤ ρ ^ 2 := by
    have hs : 0 < Real.sqrt 8 := Real.sqrt_pos.2 (by norm_num)
    have h0 : 0 ≤ 1 / Real.sqrt 8 := by positivity
    have hsq : (1 / Real.sqrt 8) ^ 2 ≤ ρ ^ 2 := by nlinarith
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq
    exact hsq
  set S : Set ℕ := {s : ℕ | 1 ≤ s ∧ (s : ℝ) ^ 2 + (if Even s then (1 : ℝ) else 0) ≤ 8 * ρ ^ 2}
  have hne : S.Nonempty := ⟨1, by simp only [S, Set.mem_ofPred_eq]; norm_num; linarith⟩
  have hbdd : BddAbove S := by
    refine ⟨⌊3 * ρ⌋₊, fun s hs => ?_⟩
    simp only [S, Set.mem_ofPred_eq] at hs
    have hρ0 : 0 ≤ ρ := le_trans (by positivity) hρ
    have h0 : (0 : ℝ) ≤ (if Even s then (1 : ℝ) else 0) := by split_ifs <;> norm_num
    exact Nat.le_floor (by nlinarith [Nat.cast_nonneg (α := ℝ) s])
  exact ⟨sSup S, Nat.sSup_mem hne hbdd, fun s hs => le_csSup hbdd hs⟩

/-- `prop:real-radius`(b), nonempty case: `rank_F D_ρ(1/4, 1/4) = 2L + 2 - s_max`. -/
theorem eRank_disk_quarter_real {ρ : ℝ} (_hρ : 1 / Real.sqrt 8 ≤ ρ) {L smax : ℕ}
    (hL : IsGreatest {k : ℕ | (2 * (k : ℝ) + 1) ^ 2 + 1 ≤ 16 * ρ ^ 2} L)
    (hsmax : IsGreatest
      {s : ℕ | 1 ≤ s ∧ (s : ℝ) ^ 2 + (if Even s then (1 : ℝ) else 0) ≤ 8 * ρ ^ 2} smax) :
    (disk F ρ (1 / 4) (1 / 4)).eRank = ((2 * L + 2 - smax : ℕ) : ℕ∞) := by
  rw [eRank_disk, corners]
  rw [← ncard_maximal_scale (by norm_num : (0 : ℝ) < 2), quarterDisk_quarter_scale]
  have hsmax_ge1 : 1 ≤ smax := hsmax.1.1
  have hL_in : ((L : ℝ) + 1 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ 4 * ρ ^ 2 := by
    have := hL.1; simp only [Set.mem_ofPred_eq] at this; linarith
  have hL_out : 4 * ρ ^ 2 < ((L + 1 : ℕ) + 1 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
    by_contra! hle
    have hmem : L + 1 ∈ {k : ℕ | (2 * (k : ℝ) + 1) ^ 2 + 1 ≤ 16 * ρ ^ 2} := by
      simp only [Set.mem_ofPred_eq]; push_cast at hle ⊢; linarith
    have := hL.2 hmem
    omega
  have hM_le : ∀ i j : ℕ, ((i : ℝ) + 1 / 2) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2 ≤ 4 * ρ ^ 2 →
      i + j ≤ smax - 1 := by
    intro i j hij
    set s := i + j + 1
    have hpar : (if Even s then (1 : ℝ) else 0) ≤ ((i : ℝ) - (j : ℝ)) ^ 2 := by
      split_ifs with hev
      · have hne : i ≠ j := by
          intro h; subst h; obtain ⟨k, hk⟩ := hev; omega
        have hdiff : (1 : ℝ) ≤ |((i : ℤ) - (j : ℤ) : ℝ)| := by
          have : (i : ℤ) - (j : ℤ) ≠ 0 := by omega
          exact_mod_cast Int.one_le_abs this
        have hsq : (1 : ℝ) ^ 2 ≤ |((i : ℝ) - (j : ℝ))| ^ 2 := by
          have : (1 : ℝ) ≤ |(i : ℝ) - (j : ℝ)| := by exact_mod_cast hdiff
          nlinarith
        rwa [sq_abs, one_pow] at hsq
      · exact sq_nonneg _
    have hsq_id : (s : ℝ) ^ 2 + ((i : ℝ) - (j : ℝ)) ^ 2 =
        2 * (((i : ℝ) + 1 / 2) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2) := by
      simp only [s]; push_cast; ring
    have hs_mem : s ∈ {t : ℕ | 1 ≤ t ∧ (t : ℝ) ^ 2 + (if Even t then (1 : ℝ) else 0) ≤ 8 * ρ ^ 2} :=
      ⟨by omega, by linarith⟩
    have := hsmax.2 hs_mem
    omega
  have hM_att : ∃ i j : ℕ, ((i : ℝ) + 1 / 2) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2 ≤ 4 * ρ ^ 2 ∧
      i + j = smax - 1 := by
    have hs_bound := hsmax.1.2
    rcases Nat.even_or_odd smax with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k - 1, k, ?_, by omega⟩
      have hev : Even smax := ⟨k, hk⟩
      rw [if_pos hev] at hs_bound
      have hk1 : 1 ≤ k := by omega
      have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
      rw [hcast]
      have hsc : (smax : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show smax = 2 * k by omega)
      rw [hsc] at hs_bound
      nlinarith
    · refine ⟨k, k, ?_, by omega⟩
      have hodd : ¬ Even smax := Nat.not_even_iff_odd.2 ⟨k, hk⟩
      rw [if_neg hodd] at hs_bound
      have hsc : (smax : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hsc] at hs_bound
      nlinarith
  have hnc := ncard_maximal_gridQuarter (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hL_in hL_out (by simpa [add_comm] using hL_in) (by simpa [add_comm] using hL_out) hM_le hM_att
  rw [hnc]
  have hsub : L + L + 1 - (smax - 1) = 2 * L + 2 - smax := by omega
  rw [hsub]

end RealRadius

section UniformAndZeroHalf

variable (F : Type*) [Field F]

/-- `prop:uniform`, first formula: `rank_F D_R(0, 0) = 2R + 1 - ⌊√2 R⌋`. -/
theorem eRank_disk_origin {R : ℕ} (_hR : 1 ≤ R) :
    (disk F (R : ℝ) 0 0).eRank = ((2 * R + 1 - ⌊Real.sqrt 2 * (R : ℝ)⌋₊ : ℕ) : ℕ∞) := by
  have h := eRank_disk_origin_real F (Nat.cast_nonneg R)
  have hfloor_sq : ⌊((R : ℝ) ^ 2)⌋₊ = R ^ 2 := by
    have : ((R : ℝ) ^ 2) = ((R ^ 2 : ℕ) : ℝ) := by push_cast; rfl
    rw [this, Nat.floor_natCast]
  rw [hfloor_sq] at h
  have hsqrt1 : Real.sqrt ((R ^ 2 : ℕ) : ℝ) = (R : ℝ) := by
    push_cast; exact Real.sqrt_sq (Nat.cast_nonneg R)
  have hsqrt2 : Real.sqrt (2 * ((R ^ 2 : ℕ) : ℝ)) = Real.sqrt 2 * (R : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg R)]
  rw [hsqrt1, Nat.floor_natCast, hsqrt2] at h
  exact h

/-- `prop:uniform`, second formula: `rank_F D_R(1/4, 1/4) = 4R - ⌊√8 R⌋`. -/
theorem eRank_disk_quarter {R : ℕ} (hR : 1 ≤ R) :
    (disk F (R : ℝ) (1 / 4) (1 / 4)).eRank = ((4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℕ) : ℕ∞) := by
  have hρ : 1 / Real.sqrt 8 ≤ (R : ℝ) := by
    have h1 : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have h2 : (1 : ℝ) ≤ Real.sqrt 8 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    have h3 : 1 / Real.sqrt 8 ≤ 1 := (div_le_one (by positivity)).2 h2
    linarith
  have hL : IsGreatest {k : ℕ | (2 * (k : ℝ) + 1) ^ 2 + 1 ≤ 16 * (R : ℝ) ^ 2} (2 * R - 1) := by
    constructor
    · simp only [Set.mem_ofPred_eq]
      have hcast : ((2 * R - 1 : ℕ) : ℝ) = 2 * (R : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega)]; push_cast; rfl
      rw [hcast]
      have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
      nlinarith
    · intro k hk
      simp only [Set.mem_ofPred_eq] at hk
      by_contra! hgt
      have hk' : (2 * R : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 2 * R ≤ k by omega)
      nlinarith
  set m := ⌊Real.sqrt 8 * (R : ℝ)⌋₊
  have hm_ge2 : 2 ≤ m := by
    apply Nat.le_floor
    have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have h8 : (2 : ℝ) ≤ Real.sqrt 8 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    push_cast; nlinarith
  have hsmax : IsGreatest
      {s : ℕ | 1 ≤ s ∧ (s : ℝ) ^ 2 + (if Even s then (1 : ℝ) else 0) ≤ 8 * (R : ℝ) ^ 2} m := by
    constructor
    · refine ⟨by omega, ?_⟩
      have h4 := eight_mul_sq_sub_floor_sq_ge_four hR
      have h4' : (m : ℝ) ^ 2 + 4 ≤ 8 * (R : ℝ) ^ 2 := by exact_mod_cast h4
      have h1 : (if Even m then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      linarith
    · intro s hs
      have h0 : (0 : ℝ) ≤ (if Even s then (1 : ℝ) else 0) := by split_ifs <;> norm_num
      have hsq : (s : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        linarith [hs.2]
      have hle : (s : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := by
        nlinarith [Nat.cast_nonneg (α := ℝ) s, mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R)]
      exact Nat.le_floor hle
  have h := eRank_disk_quarter_real F hρ hL hsmax
  rw [h]
  have heq : 2 * (2 * R - 1) + 2 - m = 4 * R - m := by omega
  rw [heq]

/-- `prop:uniform`, third formula: `rank_F D_R(1/2, 1/2) = 2R - ⌊√2 R⌋`. -/
theorem eRank_disk_half {R : ℕ} (hR : 1 ≤ R) :
    (disk F (R : ℝ) (1 / 2) (1 / 2)).eRank = ((2 * R - ⌊Real.sqrt 2 * (R : ℝ)⌋₊ : ℕ) : ℕ∞) := by
  rw [eRank_disk, corners, quarterDisk_half_eq]
  set s0 := ⌊Real.sqrt 2 * (R : ℝ)⌋₊
  have hs0_ge1 : 1 ≤ s0 := by
    apply Nat.le_floor
    have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
    push_cast; nlinarith
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
  have hL_in : (((R - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    rw [hcast]; nlinarith
  have hL_out : (R : ℝ) ^ 2 < (((R - 1 + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
    have : R - 1 + 1 = R := by omega
    rw [this]; nlinarith
  have hM_le : ∀ i j : ℕ, ((i : ℝ) + 1 / 2) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2 ≤ (R : ℝ) ^ 2 →
      i + j ≤ s0 - 1 := by
    intro i j hij
    have hsq : (((i + j + 1 : ℕ) : ℝ)) ^ 2 ≤ (Real.sqrt 2 * (R : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      push_cast
      nlinarith [sq_nonneg ((i : ℝ) - (j : ℝ))]
    have hle : ((i + j + 1 : ℕ) : ℝ) ≤ Real.sqrt 2 * (R : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) (i + j + 1), mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg (α := ℝ) R)]
    have := Nat.le_floor hle
    omega
  have hM_att : ∃ i j : ℕ, ((i : ℝ) + 1 / 2) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2 ≤ (R : ℝ) ^ 2 ∧
      i + j = s0 - 1 := by
    have hlt : s0 ^ 2 < 2 * R ^ 2 := floor_sqrt_two_sq_lt hR
    have hsq1 : s0 ^ 2 + 1 ≤ 2 * R ^ 2 := by omega
    have hsq1' : (s0 : ℝ) ^ 2 + 1 ≤ 2 * (R : ℝ) ^ 2 := by exact_mod_cast hsq1
    rcases Nat.even_or_odd s0 with ⟨k, hk⟩ | ⟨k, hk⟩
    · refine ⟨k - 1, k, ?_, by omega⟩
      have hk1 : 1 ≤ k := by omega
      have hkc : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub hk1]; simp
      have hsc : (s0 : ℝ) = 2 * (k : ℝ) := by exact_mod_cast (show s0 = 2 * k by omega)
      rw [hkc]; rw [hsc] at hsq1'; nlinarith
    · refine ⟨k, k, ?_, by omega⟩
      have hsc : (s0 : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
      rw [hsc] at hsq1'; nlinarith
  have hnc := ncard_maximal_gridQuarter (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hL_in hL_out (by simpa [add_comm] using hL_in) (by simpa [add_comm] using hL_out) hM_le hM_att
  rw [hnc]
  have heq : (R - 1) + (R - 1) + 1 - (s0 - 1) = 2 * R - s0 := by omega
  rw [heq]

/-- `prop:zero-half`: `rank_F D_R(0, 1/2) = 2R - ⌈m/2⌉`, with `m = ⌊√8 R⌋`. -/
theorem eRank_disk_zero_half {R : ℕ} (hR : 1 ≤ R) :
    (disk F (R : ℝ) 0 (1 / 2)).eRank =
      ((2 * R - ⌈(⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℝ) / 2⌉₊ : ℕ) : ℕ∞) := by
  rw [eRank_disk, corners, quarterDisk_zero_half_eq, nat_ceil_div_two]
  set m := ⌊Real.sqrt 8 * (R : ℝ)⌋₊
  have hm_ge2 : 2 ≤ m := by
    apply Nat.le_floor
    have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    have h8 : (2 : ℝ) ≤ Real.sqrt 8 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by norm_num]
      exact Real.sqrt_le_sqrt (by norm_num)
    push_cast; nlinarith
  have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
  have hx_in : (((R - 1 : ℕ) : ℝ) + 0) ^ 2 + (1 / 2 : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by
    rw [hcast]; nlinarith
  have hx_out : (R : ℝ) ^ 2 < (((R - 1 + 1 : ℕ) : ℝ) + 0) ^ 2 + (1 / 2 : ℝ) ^ 2 := by
    have : R - 1 + 1 = R := by omega
    rw [this]; nlinarith
  have hy_in : (0 : ℝ) ^ 2 + (((R - 1 : ℕ) : ℝ) + 1 / 2) ^ 2 ≤ (R : ℝ) ^ 2 := by
    rw [hcast]; nlinarith
  have hy_out : (R : ℝ) ^ 2 < (0 : ℝ) ^ 2 + (((R - 1 + 1 : ℕ) : ℝ) + 1 / 2) ^ 2 := by
    have : R - 1 + 1 = R := by omega
    rw [this]; nlinarith
  have hM_le : ∀ i j : ℕ, ((i : ℝ) + 0) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2 ≤ (R : ℝ) ^ 2 →
      i + j ≤ (m + 1) / 2 - 1 := by
    intro i j hij
    simp only [add_zero] at hij
    set s := 2 * i + 2 * j + 1
    have hsq : (s : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
      have : (s : ℝ) ^ 2 + (2 * (i : ℝ) - 2 * (j : ℝ) - 1) ^ 2 =
          8 * ((i : ℝ) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2) := by
        simp only [s]; push_cast; ring
      nlinarith [sq_nonneg (2 * (i : ℝ) - 2 * (j : ℝ) - 1)]
    have hle : (s : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := by
      nlinarith [Nat.cast_nonneg (α := ℝ) s, mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R)]
    have hsm : s ≤ m := Nat.le_floor hle
    omega
  have hM_att : ∃ i j : ℕ, ((i : ℝ) + 0) ^ 2 + ((j : ℝ) + 1 / 2) ^ 2 ≤ (R : ℝ) ^ 2 ∧
      i + j = (m + 1) / 2 - 1 := by
    set smax := 2 * ((m + 1) / 2) - 1
    have hsmax_odd : smax % 2 = 1 := by omega
    have hsmax_le : smax ≤ m := by omega
    have hlt_m := floor_sqrt_eight_sq_lt hR
    have hlt_s : smax ^ 2 < 8 * R ^ 2 := by nlinarith
    have hgap := eight_mul_sq_sub_odd_sq_ge_seven hsmax_odd hlt_s
    have hsq1 : (smax : ℝ) ^ 2 + 1 ≤ 8 * (R : ℝ) ^ 2 := by
      exact_mod_cast (show smax ^ 2 + 1 ≤ 8 * R ^ 2 by omega)
    have hmod4 : smax % 4 = 1 ∨ smax % 4 = 3 := by omega
    rcases hmod4 with h1 | h3
    · refine ⟨(smax - 1) / 4, (smax - 1) / 4, ?_, by omega⟩
      simp only [add_zero]
      have hc : (4 : ℝ) * (((smax - 1) / 4 : ℕ) : ℝ) = (smax : ℝ) - 1 := by
        have hnat : 4 * ((smax - 1) / 4) + 1 = smax := by omega
        have hreal : (4 : ℝ) * (((smax - 1) / 4 : ℕ) : ℝ) + 1 = (smax : ℝ) := by exact_mod_cast hnat
        linarith
      nlinarith
    · refine ⟨(smax + 1) / 4, (smax - 3) / 4, ?_, by omega⟩
      simp only [add_zero]
      have hc1 : (4 : ℝ) * (((smax + 1) / 4 : ℕ) : ℝ) = (smax : ℝ) + 1 := by
        have hnat : 4 * ((smax + 1) / 4) = smax + 1 := by omega
        exact_mod_cast hnat
      have hc2 : (4 : ℝ) * (((smax - 3) / 4 : ℕ) : ℝ) = (smax : ℝ) - 3 := by
        have hnat : 4 * ((smax - 3) / 4) + 3 = smax := by omega
        have hreal : (4 : ℝ) * (((smax - 3) / 4 : ℕ) : ℝ) + 3 = (smax : ℝ) := by exact_mod_cast hnat
        linarith
      nlinarith
  have hnc := ncard_maximal_gridQuarter (le_refl (0 : ℝ)) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    hx_in hx_out hy_in hy_out hM_le hM_att
  rw [hnc]
  have heq : (R - 1) + (R - 1) + 1 - ((m + 1) / 2 - 1) = 2 * R - (m + 1) / 2 := by omega
  rw [heq]

/-- `prop:zero-half`, rounded form: `rank_F D_R(0, 1/2) = 2R - round(√2 R)`. -/
theorem eRank_disk_zero_half_round {R : ℕ} (hR : 1 ≤ R) :
    (disk F (R : ℝ) 0 (1 / 2)).eRank =
      ((2 * R - (round (Real.sqrt 2 * (R : ℝ))).toNat : ℕ) : ℕ∞) := by
  rw [eRank_disk_zero_half F hR, nat_ceil_div_two, round_sqrt_two_mul_eq hR, Int.toNat_natCast]

/-- Comparison between `(0, 1/2)` and `(1/2, 1/2)` by parity of `m = ⌊√8 R⌋` (after `rem:kulpa`). -/
theorem eRank_disk_zero_half_eq_half_of_even {R : ℕ} (hR : 1 ≤ R)
    (heven : Even ⌊Real.sqrt 8 * (R : ℝ)⌋₊) :
    (disk F (R : ℝ) 0 (1 / 2)).eRank = (disk F (R : ℝ) (1 / 2) (1 / 2)).eRank := by
  rw [eRank_disk_zero_half F hR, eRank_disk_half F hR, nat_ceil_div_two, floor_sqrt_two_mul_eq]
  obtain ⟨k, hk⟩ := heven
  have : (⌊Real.sqrt 8 * (R : ℝ)⌋₊ + 1) / 2 = ⌊Real.sqrt 8 * (R : ℝ)⌋₊ / 2 := by omega
  rw [this]

theorem eRank_disk_zero_half_add_one_eq_half_of_odd {R : ℕ} (hR : 1 ≤ R)
    (hodd : Odd ⌊Real.sqrt 8 * (R : ℝ)⌋₊) :
    (disk F (R : ℝ) 0 (1 / 2)).eRank + 1 = (disk F (R : ℝ) (1 / 2) (1 / 2)).eRank := by
  rw [eRank_disk_zero_half F hR, eRank_disk_half F hR, nat_ceil_div_two, floor_sqrt_two_mul_eq]
  have hlt := floor_sqrt_eight_mul_lt_three_mul hR
  obtain ⟨k, hk⟩ := hodd
  have : 2 * R - (⌊Real.sqrt 8 * (R : ℝ)⌋₊ + 1) / 2 + 1 =
      2 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ / 2 := by omega
  exact_mod_cast this

/-- `rem:kulpa`: Kulpa's diagonal-step arithmetic matches `rank_F D_R(0, 1/2)`. -/
lemma kulpa_floor_sqrt {R : ℕ} (hR : 1 ≤ R) :
    ⌊Real.sqrt (8 * (R : ℝ) ^ 2 - 1)⌋₊ = ⌊Real.sqrt 8 * (R : ℝ)⌋₊ := by
  set m := ⌊Real.sqrt 8 * (R : ℝ)⌋₊
  have h4 := eight_mul_sq_sub_floor_sq_ge_four hR
  have hlo : (m : ℝ) ≤ Real.sqrt (8 * (R : ℝ) ^ 2 - 1) := by
    rw [← Real.sqrt_sq (Nat.cast_nonneg m)]
    apply Real.sqrt_le_sqrt
    have : (m : ℝ) ^ 2 + 4 ≤ 8 * (R : ℝ) ^ 2 := by exact_mod_cast h4
    linarith
  have hhi : Real.sqrt (8 * (R : ℝ) ^ 2 - 1) < (m : ℝ) + 1 := by
    have hm_lt : Real.sqrt 8 * (R : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
    have hsq : 8 * (R : ℝ) ^ 2 < ((m : ℝ) + 1) ^ 2 := by
      have : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R)]
    rw [Real.sqrt_lt' (by positivity)]
    linarith
  exact le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt (Real.sqrt_nonneg _)).2 (by push_cast; exact hhi))) (Nat.le_floor hlo)

theorem kulpa_diag_steps_div_four {R : ℕ} (hR : 1 ≤ R) :
    let α := (1 + Real.sqrt (8 * (R : ℝ) ^ 2 - 1)) / 4
    let s := 4 * (2 * R - ⌊2 * α⌋₊)
    (⌊2 * α⌋₊ = ⌈(⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℝ) / 2⌉₊) ∧
      ((s / 4 : ℕ) : ℕ∞) = (disk F (R : ℝ) 0 (1 / 2)).eRank := by
  intro α s
  set m := ⌊Real.sqrt 8 * (R : ℝ)⌋₊
  have hfl : ⌊Real.sqrt (8 * (R : ℝ) ^ 2 - 1)⌋₊ = m := kulpa_floor_sqrt hR
  have hlo : (m : ℝ) ≤ Real.sqrt (8 * (R : ℝ) ^ 2 - 1) := by
    rw [← hfl]; exact Nat.floor_le (Real.sqrt_nonneg _)
  have hhi : Real.sqrt (8 * (R : ℝ) ^ 2 - 1) < (m : ℝ) + 1 := by
    rw [← hfl]; exact Nat.lt_floor_add_one _
  have h2α : 2 * α = (1 + Real.sqrt (8 * (R : ℝ) ^ 2 - 1)) / 2 := by
    simp only [α]; ring
  have hfl2α : ⌊2 * α⌋₊ = (m + 1) / 2 := by
    rw [h2α]
    have h1 : (((m + 1) / 2 : ℕ) : ℝ) ≤ (1 + Real.sqrt (8 * (R : ℝ) ^ 2 - 1)) / 2 := by
      have : 2 * ((m + 1) / 2 : ℕ) ≤ m + 1 := by omega
      have : 2 * (((m + 1) / 2 : ℕ) : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast this
      linarith
    have h2 : (1 + Real.sqrt (8 * (R : ℝ) ^ 2 - 1)) / 2 < (((m + 1) / 2 : ℕ) : ℝ) + 1 := by
      have : m + 2 ≤ 2 * ((m + 1) / 2) + 2 := by omega
      have : (m : ℝ) + 2 ≤ 2 * (((m + 1) / 2 : ℕ) : ℝ) + 2 := by exact_mod_cast this
      linarith
    have hpos : 0 ≤ (1 + Real.sqrt (8 * (R : ℝ) ^ 2 - 1)) / 2 := by positivity
    exact le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt hpos).2 (by push_cast; exact h2))) (Nat.le_floor h1)
  refine ⟨?_, ?_⟩
  · rw [hfl2α, nat_ceil_div_two]
  · simp only [s, Nat.mul_div_right _ (by norm_num : 0 < 4)]
    rw [eRank_disk_zero_half F hR, hfl2α, nat_ceil_div_two]

/-- `rem:additive-id`: `rank_F D_R(1/4, 1/4) = rank_F D_R(0, 1/2) + rank_F D_R(1/2, 1/2)`. -/
theorem eRank_disk_additive_identity {R : ℕ} (hR : 1 ≤ R) :
    (disk F (R : ℝ) (1 / 4) (1 / 4)).eRank =
      (disk F (R : ℝ) 0 (1 / 2)).eRank + (disk F (R : ℝ) (1 / 2) (1 / 2)).eRank := by
  rw [eRank_disk_quarter F hR, eRank_disk_zero_half F hR, eRank_disk_half F hR,
    nat_ceil_div_two, floor_sqrt_two_mul_eq]
  have hlt := floor_sqrt_eight_mul_lt_three_mul hR
  have hnat : 4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ =
      (2 * R - (⌊Real.sqrt 8 * (R : ℝ)⌋₊ + 1) / 2) + (2 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ / 2) := by
    omega
  exact_mod_cast hnat

end UniformAndZeroHalf

section ExamplesAndTable

variable (F : Type*) [Field F]

private lemma floor_sqrt_mul_eq_of_sq {k a R : ℕ} (h1 : k ^ 2 ≤ a * R ^ 2)
    (h2 : a * R ^ 2 < (k + 1) ^ 2) :
    ⌊Real.sqrt (a : ℝ) * (R : ℝ)⌋₊ = k := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hR : (0 : ℝ) ≤ R := Nat.cast_nonneg R
  have hlo : (k : ℝ) ≤ Real.sqrt (a : ℝ) * (R : ℝ) := by
    have hsq : (k : ℝ) ^ 2 ≤ (Real.sqrt (a : ℝ) * (R : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha]; exact_mod_cast h1
    nlinarith [Nat.cast_nonneg (α := ℝ) k, mul_nonneg (Real.sqrt_nonneg (a : ℝ)) hR]
  have hhi : Real.sqrt (a : ℝ) * (R : ℝ) < (k : ℝ) + 1 := by
    have hsq : (Real.sqrt (a : ℝ) * (R : ℝ)) ^ 2 < ((k : ℝ) + 1) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt ha]; exact_mod_cast h2
    nlinarith [Nat.cast_nonneg (α := ℝ) k, mul_nonneg (Real.sqrt_nonneg (a : ℝ)) hR]
  exact le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 (by push_cast; exact hhi))) (Nat.le_floor hlo)

/-- Example (`D_5(0, 0)`): exact rank is `4` over every field. -/
theorem eRank_disk_five_origin : (disk F 5 0 0).eRank = 4 := by
  have h := eRank_disk_origin F (R := 5) (by norm_num)
  have hfl : ⌊Real.sqrt 2 * (5 : ℝ)⌋₊ = 7 := by
    simpa using floor_sqrt_mul_eq_of_sq (k := 7) (a := 2) (R := 5) (by norm_num) (by norm_num)
  rw [Nat.cast_ofNat, hfl] at h
  exact h

/-- Example (`D_5(0, 0)`): positive row lengths for `i = 0, 1, 2, 3, 4, 5` are `11, 9, 9, 9, 7, 1`. -/
theorem support_five_origin_row_lengths :
    let rowLen (i : ℤ) : ℕ := ({j : ℤ | (i, j) ∈ support 5 0 0}).ncard
    rowLen 0 = 11 ∧ rowLen 1 = 9 ∧ rowLen 2 = 9 ∧ rowLen 3 = 9 ∧ rowLen 4 = 7 ∧ rowLen 5 = 1 := by
  have hcard : ∀ (i : ℤ) (k : ℕ),
      (i ^ 2 + (k : ℤ) ^ 2 ≤ 25) → (25 < i ^ 2 + ((k : ℤ) + 1) ^ 2) →
      ({j : ℤ | (i, j) ∈ support 5 0 0}).ncard = 2 * k + 1 := by
    intro i k h1 h2
    have hset : {j : ℤ | (i, j) ∈ support 5 0 0} = (Finset.Icc (-(k : ℤ)) (k : ℤ) : Set ℤ) := by
      ext j
      simp only [support, sub_zero, Finset.mem_coe, Finset.mem_Icc, Set.mem_ofPred_eq]
      have hiff : (i : ℝ) ^ 2 + (j : ℝ) ^ 2 ≤ 5 ^ 2 ↔ i ^ 2 + j ^ 2 ≤ 25 := by
        have hcast : (i : ℝ) ^ 2 + (j : ℝ) ^ 2 = ((i ^ 2 + j ^ 2 : ℤ) : ℝ) := by push_cast; rfl
        have h25 : (5 : ℝ) ^ 2 = ((25 : ℤ) : ℝ) := by norm_num
        rw [hcast, h25, Int.cast_le]
      rw [hiff]
      constructor
      · intro hj
        constructor <;> nlinarith
      · rintro ⟨hj1, hj2⟩
        nlinarith
    rw [hset, Set.ncard_coe_finset, Int.card_Icc]
    omega
  refine ⟨hcard 0 5 (by norm_num) (by norm_num),
          hcard 1 4 (by norm_num) (by norm_num),
          hcard 2 4 (by norm_num) (by norm_num),
          hcard 3 4 (by norm_num) (by norm_num),
          hcard 4 3 (by norm_num) (by norm_num),
          hcard 5 0 (by norm_num) (by norm_num)⟩

/-- `tab:headline`: exact ranks at `R = 5, 10, 100, 1000` over every field `F`. -/
theorem tab_headline_ranks :
    ((disk F 5 0 0).eRank = 4 ∧ (disk F 5 (1 / 4) (1 / 4)).eRank = 6) ∧
    ((disk F 10 0 0).eRank = 7 ∧ (disk F 10 (1 / 4) (1 / 4)).eRank = 12) ∧
    ((disk F 100 0 0).eRank = 60 ∧ (disk F 100 (1 / 4) (1 / 4)).eRank = 118) ∧
    ((disk F 1000 0 0).eRank = 587 ∧ (disk F 1000 (1 / 4) (1 / 4)).eRank = 1172) := by
  have h5_0 : (disk F 5 0 0).eRank = 4 := eRank_disk_five_origin F
  have h5_q : (disk F 5 (1 / 4) (1 / 4)).eRank = 6 := by
    have h := eRank_disk_quarter F (R := 5) (by norm_num)
    have hfl : ⌊Real.sqrt 8 * (5 : ℝ)⌋₊ = 14 := by
      simpa using floor_sqrt_mul_eq_of_sq (k := 14) (a := 8) (R := 5) (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, hfl] at h; exact h
  have h10_0 : (disk F 10 0 0).eRank = 7 := by
    have h := eRank_disk_origin F (R := 10) (by norm_num)
    have hfl : ⌊Real.sqrt 2 * (10 : ℝ)⌋₊ = 14 := by
      simpa using floor_sqrt_mul_eq_of_sq (k := 14) (a := 2) (R := 10) (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, hfl] at h; exact h
  have h10_q : (disk F 10 (1 / 4) (1 / 4)).eRank = 12 := by
    have h := eRank_disk_quarter F (R := 10) (by norm_num)
    have hfl : ⌊Real.sqrt 8 * (10 : ℝ)⌋₊ = 28 := by
      simpa using floor_sqrt_mul_eq_of_sq (k := 28) (a := 8) (R := 10) (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, hfl] at h; exact h
  have h100_0 : (disk F 100 0 0).eRank = 60 := by
    have h := eRank_disk_origin F (R := 100) (by norm_num)
    have hfl : ⌊Real.sqrt 2 * (100 : ℝ)⌋₊ = 141 := by
      simpa using floor_sqrt_mul_eq_of_sq (k := 141) (a := 2) (R := 100) (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, hfl] at h; exact h
  have h100_q : (disk F 100 (1 / 4) (1 / 4)).eRank = 118 := by
    have h := eRank_disk_quarter F (R := 100) (by norm_num)
    have hfl : ⌊Real.sqrt 8 * (100 : ℝ)⌋₊ = 282 := by
      simpa using floor_sqrt_mul_eq_of_sq (k := 282) (a := 8) (R := 100) (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, hfl] at h; exact h
  have h1000_0 : (disk F 1000 0 0).eRank = 587 := by
    have h := eRank_disk_origin F (R := 1000) (by norm_num)
    have hfl : ⌊Real.sqrt 2 * (1000 : ℝ)⌋₊ = 1414 := by
      simpa using floor_sqrt_mul_eq_of_sq (k := 1414) (a := 2) (R := 1000) (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, hfl] at h; exact h
  have h1000_q : (disk F 1000 (1 / 4) (1 / 4)).eRank = 1172 := by
    have h := eRank_disk_quarter F (R := 1000) (by norm_num)
    have hfl : ⌊Real.sqrt 8 * (1000 : ℝ)⌋₊ = 2828 := by
      simpa using floor_sqrt_mul_eq_of_sq (k := 2828) (a := 8) (R := 1000) (by norm_num) (by norm_num)
    rw [Nat.cast_ofNat, hfl] at h; exact h
  exact ⟨⟨h5_0, h5_q⟩, ⟨h10_0, h10_q⟩, ⟨h100_0, h100_q⟩, ⟨h1000_0, h1000_q⟩⟩

/-- `tab:headline`: rounded 3-decimal ratios `1.500`, `1.714`, `1.967`, `1.997`. -/
theorem tab_headline_ratios :
    |(6 : ℝ) / 4 - 1.500| < 0.0005 ∧
    |(12 : ℝ) / 7 - 1.714| < 0.0005 ∧
    |(118 : ℝ) / 60 - 1.967| < 0.0005 ∧
    |(1172 : ℝ) / 587 - 1.997| < 0.0005 := by
  norm_num

/-- `obs:noninteger`, named radius `ρ = 1.1`: `(1/4, 1/4)` does not maximise rank
(`rank D_{1.1}(1/4, 1/4) = 1 < 2 = rank D_{1.1}(0, 0)`). -/
theorem quarter_beaten_at_1_1 :
    (disk F (11 / 10) (1 / 4) (1 / 4)).eRank < (disk F (11 / 10) 0 0).eRank := by
  have h0 : (disk F (11 / 10) 0 0).eRank = 2 := by
    have h := eRank_disk_origin_real F (ρ := 11 / 10) (by norm_num)
    have hfl : ⌊(11 / 10 : ℝ) ^ 2⌋₊ = 1 := by
      exact le_antisymm
        (Nat.lt_succ_iff.1 ((Nat.floor_lt (by norm_num)).2 (by norm_num)))
        (Nat.le_floor (by norm_num))
    rw [hfl] at h
    have hfl1 : ⌊Real.sqrt ((1 : ℕ) : ℝ)⌋₊ = 1 := by norm_num
    have hfl2 : ⌊Real.sqrt (2 * ((1 : ℕ) : ℝ))⌋₊ = 1 := by
      simpa using floor_sqrt_mul_eq_of_sq (k := 1) (a := 2) (R := 1) (by norm_num) (by norm_num)
    rw [hfl1, hfl2] at h
    exact h
  have hq : (disk F (11 / 10) (1 / 4) (1 / 4)).eRank = 1 := by
    have hρ : 1 / Real.sqrt 8 ≤ (11 / 10 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 8 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h2 : 1 / Real.sqrt 8 ≤ 1 := (div_le_one (by positivity)).2 h1
      linarith
    have hL : IsGreatest {k : ℕ | (2 * (k : ℝ) + 1) ^ 2 + 1 ≤ 16 * (11 / 10 : ℝ) ^ 2} 1 := by
      constructor
      · simp only [Set.mem_ofPred_eq]; norm_num
      · intro k hk; simp only [Set.mem_ofPred_eq] at hk
        by_contra! hgt; have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
    have hs : IsGreatest
        {s : ℕ | 1 ≤ s ∧ (s : ℝ) ^ 2 + (if Even s then (1 : ℝ) else 0) ≤ 8 * (11 / 10 : ℝ) ^ 2} 3 := by
      constructor
      · refine ⟨by norm_num, ?_⟩
        have : ¬ Even (3 : ℕ) := by decide
        rw [if_neg this]; norm_num
      · intro s hs; by_contra! hgt
        have hs4 : (4 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hgt
        have h0 : (0 : ℝ) ≤ (if Even s then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        nlinarith [hs.2]
    have h := eRank_disk_quarter_real F hρ hL hs
    simpa using h
  rw [hq, h0]
  norm_num

/-- `obs:noninteger`, named radius `ρ = 2.2`: `(1/4, 1/4)` does not maximise rank
(`rank D_{2.2}(1/4, 1/4) = 2 < 3 = rank D_{2.2}(0, 0)`). -/
theorem quarter_beaten_at_2_2 :
    (disk F (22 / 10) (1 / 4) (1 / 4)).eRank < (disk F (22 / 10) 0 0).eRank := by
  have h0 : (disk F (22 / 10) 0 0).eRank = 3 := by
    have h := eRank_disk_origin_real F (ρ := 22 / 10) (by norm_num)
    have hfl : ⌊(22 / 10 : ℝ) ^ 2⌋₊ = 4 := by
      exact le_antisymm
        (Nat.lt_succ_iff.1 ((Nat.floor_lt (by norm_num)).2 (by norm_num)))
        (Nat.le_floor (by norm_num))
    rw [hfl] at h
    have hfl1 : ⌊Real.sqrt ((4 : ℕ) : ℝ)⌋₊ = 2 := by
      have : Real.sqrt (4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      push_cast; rw [this]; norm_num
    have hfl2 : ⌊Real.sqrt (2 * ((4 : ℕ) : ℝ))⌋₊ = 2 := by
      have h8 : Real.sqrt (2 * ((4 : ℕ) : ℝ)) = Real.sqrt ((8 : ℕ) : ℝ) * ((1 : ℕ) : ℝ) := by norm_num
      rw [h8]
      exact floor_sqrt_mul_eq_of_sq (k := 2) (a := 8) (R := 1) (by norm_num) (by norm_num)
    rw [hfl1, hfl2] at h
    exact h
  have hq : (disk F (22 / 10) (1 / 4) (1 / 4)).eRank = 2 := by
    have hρ : 1 / Real.sqrt 8 ≤ (22 / 10 : ℝ) := by
      have h1 : (1 : ℝ) ≤ Real.sqrt 8 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have h2 : 1 / Real.sqrt 8 ≤ 1 := (div_le_one (by positivity)).2 h1
      linarith
    have hL : IsGreatest {k : ℕ | (2 * (k : ℝ) + 1) ^ 2 + 1 ≤ 16 * (22 / 10 : ℝ) ^ 2} 3 := by
      constructor
      · simp only [Set.mem_ofPred_eq]; norm_num
      · intro k hk; simp only [Set.mem_ofPred_eq] at hk
        by_contra! hgt; have : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hgt
        nlinarith
    have hs : IsGreatest
        {s : ℕ | 1 ≤ s ∧ (s : ℝ) ^ 2 + (if Even s then (1 : ℝ) else 0) ≤ 8 * (22 / 10 : ℝ) ^ 2} 6 := by
      constructor
      · refine ⟨by norm_num, ?_⟩
        have : Even (6 : ℕ) := by decide
        rw [if_pos this]; norm_num
      · intro s hs; by_contra! hgt
        have hs7 : (7 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hgt
        have h0 : (0 : ℝ) ≤ (if Even s then (1 : ℝ) else 0) := by split_ifs <;> norm_num
        nlinarith [hs.2]
    have h := eRank_disk_quarter_real F hρ hL hs
    simpa using h
  rw [hq, h0]
  norm_num

end ExamplesAndTable

end LatticeDisk
