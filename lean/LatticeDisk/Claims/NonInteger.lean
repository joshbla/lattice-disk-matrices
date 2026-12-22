import LatticeDisk.Claims.NonInteger.Part8

/-!
# The grid search over non-integer radii (`obs:noninteger`)
-/

namespace LatticeDisk

namespace NonInteger

open Eval

lemma eRank_eq_gridRank (F : Type*) [Field F] (k : ℕ) {p q : ℕ} (hp : p ≤ 20) (hq : q ≤ 20) :
    (disk F ((k : ℝ) / 10) ((p : ℝ) / 40) ((q : ℝ) / 40)).eRank = gridRank k p q := by
  have h := eRank_disk_eq_rankEval F (N := 16 * k ^ 2) (Q := 40) (p := p) (q := q)
    (n := 2 * (k / 10) + 2) (ρ := (k : ℝ) / 10) (by norm_num) (by omega) (by omega)
    (by push_cast; ring) (by
      rw [show (2 * (k / 10) + 2) / 2 = k / 10 + 1 by omega,
        show 16 * k ^ 2 = (4 * k) ^ 2 by ring]
      exact Nat.pow_lt_pow_left (by omega) (by norm_num))
  simpa [gridRank] using h

lemma gridRank_comm (k : ℕ) {p q : ℕ} (hp : p ≤ 20) (hq : q ≤ 20) :
    gridRank k p q = gridRank k q p := by
  have h1 := eRank_eq_gridRank ℚ k hp hq
  have h2 := eRank_eq_gridRank ℚ k hq hp
  rw [eRank_disk, ncard_corners_swap, ← eRank_disk ℚ, h2] at h1
  exact_mod_cast h1.symm

lemma le_of_unbeaten {k : ℕ} (h : unbeaten k = true) {p q : ℕ} (hp : p ≤ 20) (hq : q ≤ 20) :
    gridRank k p q ≤ gridRank k 10 10 := by
  have key : ∀ p q, p ≤ 20 → q ≤ p → gridRank k p q ≤ gridRank k 10 10 := by
    intro p q hp hq
    rw [unbeaten, List.all_eq_true] at h
    have h1 := h p (List.mem_range.2 (by omega))
    rw [List.all_eq_true] at h1
    exact Nat.le_of_ble_eq_true (h1 q (List.mem_range.2 (by omega)))
  rcases le_total q p with h1 | h1
  · exact key p q hp h1
  · rw [gridRank_comm k hp hq]; exact key q p hq h1

lemma of_block {m k : ℕ} (h : block m = true) (h1 : m ≤ k) (h2 : k < m + 5) :
    (listed k || unbeaten k) = true := by
  rw [block, List.all_eq_true] at h
  have := h (k - m) (List.mem_range.2 (by omega))
  rwa [show m + (k - m) = k by omega] at this

lemma listed_or_unbeaten {k : ℕ} (h1 : 10 ≤ k) (h2 : k ≤ 600) :
    (listed k || unbeaten k) = true := by
  rcases h2.eq_or_lt with rfl | h2
  · exact block_600
  obtain ⟨t, r, ht, hr, rfl⟩ : ∃ t r, t < 118 ∧ r < 5 ∧ k = 10 + 5 * t + r :=
    ⟨(k - 10) / 5, (k - 10) % 5, by omega, by omega, by omega⟩
  refine of_block (m := 10 + 5 * t) ?_ (by omega) (by omega)
  have : ∀ m ∈ ([10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 85, 90, 95, 100, 105,
      110, 115, 120, 125, 130, 135, 140, 145, 150, 155, 160, 165, 170, 175, 180, 185, 190,
      195, 200, 205, 210, 215, 220, 225, 230, 235, 240, 245, 250, 255, 260, 265, 270, 275,
      280, 285, 290, 295, 300, 305, 310, 315, 320, 325, 330, 335, 340, 345, 350, 355, 360,
      365, 370, 375, 380, 385, 390, 395, 400, 405, 410, 415, 420, 425, 430, 435, 440, 445,
      450, 455, 460, 465, 470, 475, 480, 485, 490, 495, 500, 505, 510, 515, 520, 525, 530,
      535, 540, 545, 550, 555, 560, 565, 570, 575, 580, 585, 590, 595] : List ℕ), block m = true := by
    simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
    exact ⟨block_10, block_15, block_20, block_25, block_30, block_35, block_40, block_45,
      block_50, block_55, block_60, block_65, block_70, block_75, block_80, block_85,
      block_90, block_95, block_100, block_105, block_110, block_115, block_120, block_125,
      block_130, block_135, block_140, block_145, block_150, block_155, block_160,
      block_165, block_170, block_175, block_180, block_185, block_190, block_195,
      block_200, block_205, block_210, block_215, block_220, block_225, block_230,
      block_235, block_240, block_245, block_250, block_255, block_260, block_265,
      block_270, block_275, block_280, block_285, block_290, block_295, block_300,
      block_305, block_310, block_315, block_320, block_325, block_330, block_335,
      block_340, block_345, block_350, block_355, block_360, block_365, block_370,
      block_375, block_380, block_385, block_390, block_395, block_400, block_405,
      block_410, block_415, block_420, block_425, block_430, block_435, block_440,
      block_445, block_450, block_455, block_460, block_465, block_470, block_475,
      block_480, block_485, block_490, block_495, block_500, block_505, block_510,
      block_515, block_520, block_525, block_530, block_535, block_540, block_545,
      block_550, block_555, block_560, block_565, block_570, block_575, block_580,
      block_585, block_590, block_595⟩
  refine this _ ?_
  have hmem : ∀ t < 118, 10 + 5 * t ∈ ([10, 15, 20, 25, 30, 35, 40, 45, 50, 55, 60, 65, 70, 75, 80, 85, 90, 95, 100, 105,
      110, 115, 120, 125, 130, 135, 140, 145, 150, 155, 160, 165, 170, 175, 180, 185, 190,
      195, 200, 205, 210, 215, 220, 225, 230, 235, 240, 245, 250, 255, 260, 265, 270, 275,
      280, 285, 290, 295, 300, 305, 310, 315, 320, 325, 330, 335, 340, 345, 350, 355, 360,
      365, 370, 375, 380, 385, 390, 395, 400, 405, 410, 415, 420, 425, 430, 435, 440, 445,
      450, 455, 460, 465, 470, 475, 480, 485, 490, 495, 500, 505, 510, 515, 520, 525, 530,
      535, 540, 545, 550, 555, 560, 565, 570, 575, 580, 585, 590, 595] : List ℕ) := by decide +kernel
  exact hmem t ht

lemma witnesses_spec : ∀ w ∈ witnesses, 10 ≤ w.1 ∧ w.1 ≤ 600 ∧ w.2.1 ≤ 20 ∧ w.2.2 ≤ 20 ∧
    gridRank w.1 10 10 < gridRank w.1 w.2.1 w.2.2 := by
  decide +kernel

lemma listed_iff {k : ℕ} : listed k = true ↔ k ∈ witnesses.map Prod.fst := by
  simp only [listed, List.any_eq_true, List.mem_map]
  exact exists_congr fun w => and_congr_right fun _ =>
    ⟨fun h => Nat.eq_of_beq_eq_true h, fun h => h ▸ Nat.beq_refl _⟩

/-- Some centre of the grid has larger rank than the quarter shift at radius `k / 10`. -/
def Beaten (F : Type*) [Field F] (k : ℕ) : Prop :=
  ∃ p q : ℕ, p ≤ 20 ∧ q ≤ 20 ∧ (disk F ((k : ℝ) / 10) (1 / 4) (1 / 4)).eRank <
    (disk F ((k : ℝ) / 10) ((p : ℝ) / 40) ((q : ℝ) / 40)).eRank

lemma beaten_iff (F : Type*) [Field F] {k : ℕ} (h1 : 10 ≤ k) (h2 : k ≤ 600) :
    Beaten F k ↔ k ∈ witnesses.map Prod.fst := by
  have hq : (disk F ((k : ℝ) / 10) (1 / 4) (1 / 4)).eRank = gridRank k 10 10 := by
    rw [← eRank_eq_gridRank F k (by norm_num) (by norm_num)]
    norm_num
  constructor
  · rintro ⟨p, q, hp, hq', h⟩
    rw [hq, eRank_eq_gridRank F k hp hq', Nat.cast_lt] at h
    have h3 := listed_or_unbeaten h1 h2
    rw [Bool.or_eq_true] at h3
    rcases h3 with h3 | h3
    · exact listed_iff.1 h3
    · exact absurd (le_of_unbeaten h3 hp hq') (not_le.2 h)
  · rw [List.mem_map]
    rintro ⟨w, hw, rfl⟩
    obtain ⟨-, -, h3, h4, h5⟩ := witnesses_spec w hw
    exact ⟨w.2.1, w.2.2, h3, h4, by rw [hq, eRank_eq_gridRank F _ h3 h4]; exact_mod_cast h5⟩

end NonInteger

open NonInteger in
/-- `obs:noninteger`: of the `591` radii `1.0, 1.1, …, 60.0`, exactly `114` have a centre in
`{0, 1/40, …, 1/2}²` whose rank exceeds that of the quarter shift; `1.1` and `2.2` are among them. -/
theorem noninteger_grid (F : Type*) [Field F] :
    (Set.Icc 10 600 : Set ℕ).ncard = 591 ∧ {k ∈ Set.Icc 10 600 | Beaten F k}.ncard = 114 ∧
      Beaten F 11 ∧ Beaten F 22 := by
  refine ⟨by rw [Set.ncard_eq_toFinset_card']; simp, ?_, ?_, ?_⟩
  · have h : {k ∈ Set.Icc 10 600 | Beaten F k} = ((witnesses.map Prod.fst).toFinset : Set ℕ) := by
      ext k
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, List.coe_toFinset]
      constructor
      · rintro ⟨⟨h1, h2⟩, h⟩
        exact (beaten_iff F h1 h2).1 h
      · intro h
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 h
        obtain ⟨h1, h2, -⟩ := witnesses_spec w hw
        exact ⟨⟨h1, h2⟩, (beaten_iff F h1 h2).2 h⟩
    rw [h, Set.ncard_coe_finset]
    decide +kernel
  · exact (beaten_iff F (by norm_num) (by norm_num)).2 (by decide +kernel)
  · exact (beaten_iff F (by norm_num) (by norm_num)).2 (by decide +kernel)

end LatticeDisk
