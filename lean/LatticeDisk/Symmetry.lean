import LatticeDisk.Corners

/-!
# Symmetries of the centre (Section 1)

Integer translations, reflections and transposition reduce every centre to `[0, 1/2]²`.
-/

namespace LatticeDisk

variable {ρ a b : ℝ}

lemma folded_add_int (a : ℝ) (n : ℤ) : folded (a + n) = folded a := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨i - n, by push_cast; congr 1; ring⟩
  · rintro ⟨i, rfl⟩
    exact ⟨i + n, by push_cast; congr 1; ring⟩

lemma folded_neg (a : ℝ) : folded (-a) = folded a := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨-i, by push_cast; rw [← abs_neg]; congr 1; ring⟩
  · rintro ⟨i, rfl⟩
    exact ⟨-i, by push_cast; rw [← abs_neg]; congr 1; ring⟩

/-- Every real is equivalent, under integer translation and reflection, to one in `[0, 1/2]`. -/
lemma exists_folded_eq (a : ℝ) : ∃ a' ∈ Set.Icc (0 : ℝ) (1 / 2), folded a' = folded a := by
  have h0 := Int.fract_nonneg a
  have h1 := Int.fract_lt_one a
  have h : folded (Int.fract a) = folded a := by
    conv_rhs => rw [← Int.fract_add_floor a]
    exact (folded_add_int _ _).symm
  rcases le_total (Int.fract a) (1 / 2) with h2 | h2
  · exact ⟨_, ⟨h0, h2⟩, h⟩
  · refine ⟨1 - Int.fract a, ⟨by linarith, by linarith⟩, ?_⟩
    rw [← h, ← folded_neg (Int.fract a), ← folded_add_int (-Int.fract a) 1]
    congr 1
    push_cast
    ring

lemma corners_congr {a' b' : ℝ} (ha : folded a' = folded a) (hb : folded b' = folded b) :
    corners ρ a' b' = corners ρ a b := by
  simp only [corners, quarterDisk, ha, hb]

/-- Every centre has the same rank as some centre in `[0, 1/2]²`, over every field. -/
theorem exists_reduced_centre (a b : ℝ) :
    ∃ a' ∈ Set.Icc (0 : ℝ) (1 / 2), ∃ b' ∈ Set.Icc (0 : ℝ) (1 / 2),
      ∀ ρ : ℝ, ∀ (F : Type*) [Field F], (disk F ρ a' b').eRank = (disk F ρ a b).eRank := by
  obtain ⟨a', ha', h1⟩ := exists_folded_eq a
  obtain ⟨b', hb', h2⟩ := exists_folded_eq b
  refine ⟨a', ha', b', hb', fun ρ F _ => ?_⟩
  rw [eRank_disk, eRank_disk, corners_congr h1 h2]

end LatticeDisk
