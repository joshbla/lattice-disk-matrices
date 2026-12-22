import LatticeDisk.Radial.Geometry
import LatticeDisk.Radial.Connect

/-!
# Disk reduction (`thm:disk-reduction`)
-/

namespace LatticeDisk.Radial

open Ferrers

variable {a b ρ : ℝ} {d : ℕ}

/-- The upper bound `κ_d ≤ min (N, M, B + d - 1)` for a nonempty disk. -/
lemma kappa_le_min (h : 0 < numRows ρ a b) (d : ℕ) :
    kappa d (shape ρ a b) ≤ min (numRows ρ a b) (min (numCols ρ a b) (B (shape ρ a b) + d - 1)) := by
  have h1 := kappa_add_one_le d h
  exact le_min (kappa_le_numRows d _) (le_min (kappa_le_numCols d _) (by omega))

lemma numRows_pos_of_int {R : ℕ} (hR : 1 ≤ R) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) : 0 < numRows R a b := by
  rw [numRows_pos ha hb]
  have : (1 : ℝ) ≤ R := by exact_mod_cast hR
  nlinarith [ha.1, ha.2, hb.1, hb.2]

/-- Transposed form of a statement about long rows. -/
lemma col_long {e : ℕ} {ρ a b : ℝ}
    (h : ∀ i p, i < p → p < (shape ρ b a).colLen 0 →
      (shape ρ b a).rowLen i + 2 ≤ (shape ρ b a).rowLen p + (p - i) →
      (shape ρ b a).rowLen 0 ≤ (shape ρ b a).rowLen i + i + e) :
    ∀ i p, i < p → p < (shape ρ a b).rowLen 0 →
      (shape ρ a b).colLen i + 2 ≤ (shape ρ a b).colLen p + (p - i) →
      (shape ρ a b).colLen 0 ≤ (shape ρ a b).colLen i + i + e := by
  intro i p h1 h2 h3
  rw [← colLen_shape ρ b a] at h2
  rw [colLen_shape, colLen_shape] at h3 ⊢
  exact h i p h1 h2 h3

/-- **Theorem `thm:disk-reduction`(a), integer radius**: `κ_d(D̃_R(a, b)) = min (N, M, B + d - 1)`
for every integer `R ≥ 1`, every centre in `Ω` and every `d ≥ 2`. -/
theorem disk_reduction_int {R : ℕ} (hR : 1 ≤ R) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (hd : 2 ≤ d) :
    kappa d (shape R a b) =
      min (numRows R a b) (min (numCols R a b) (B (shape R a b) + d - 1)) := by
  refine le_antisymm (kappa_le_min (numRows_pos_of_int hR ha hb) d) ?_
  have hline := le_lineCost_of_antidiag (F := shape R a b)
    (L := min (numRows R a b) (numCols R a b)) (min_le_left _ _)
    (antidiag_int hR ha hb (min_le_left _ _) (min_le_right _ _))
  exact kappa_lower (noFastSlow _ _ _) hd 0 hline (row_long_int ha hb)
    (col_long (row_long_int hb ha))

/-- The generic rank stated with `r`, `m` and the surplus `δ`. -/
lemma B_eq (h : 0 < numRows ρ a b) :
    B (shape ρ a b) = numLengths (shape ρ a b) + (delta (shape ρ a b)).toNat := by
  have h1 := delta_nonneg h
  unfold delta at *
  omega

/-- **Theorem `thm:disk-reduction`(a), generic rank**: over every extension `L` of `ℚ(a, b)`, for
`m ≥ 1` the generic rank of a degree-`m` radial polynomial filling of `D_R(a, b)` is
`min (N, M, r + m + δ_R(a, b))`, with `r` the indicator rank over any field `K`. -/
theorem disk_reduction_generic {R : ℕ} (hR : 1 ≤ R) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) {m : ℕ} (hm : 1 ≤ m) (L : Type*) [Field L]
    [Algebra (centreField a b) L] (K : Type*) [Field K] {r : ℕ} (hr : (disk K R a b).eRank = r) :
    0 ≤ delta (shape R a b) ∧
    IsGenericRank L m R a b
      (min (numRows R a b) (min (numCols R a b) (r + m + (delta (shape R a b)).toNat))) := by
  have h0 := numRows_pos_of_int hR ha hb
  refine ⟨delta_nonneg h0, ?_⟩
  have h1 := isGenericRank_kappa L ha hb m (R : ℝ)
  rw [disk_reduction_int hR ha hb (by omega), B_eq h0] at h1
  rw [eRank_disk_eq_numLengths K ha hb] at hr
  have hr' : numLengths (shape R a b) = r := by exact_mod_cast hr
  rw [hr'] at h1
  convert h1 using 3
  omega

/-- **Theorem `thm:disk-reduction`(c), real radii**: for every real `ρ ≥ √(a² + b²)` and `d ≥ 2`,
some optimal partition uses at most one rectangle, and `κ_d` is within `2` of
`min (N, M, B + d - 1)`. -/
theorem disk_reduction_real (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hρ : Real.sqrt (a ^ 2 + b ^ 2) ≤ ρ) (hd : 2 ≤ d) :
    (∃ Rs Ls Cs, IsPartition (shape ρ a b).cells Rs Ls Cs ∧ Rs.length ≤ 1 ∧
      cost d Rs Ls Cs = kappa d (shape ρ a b)) ∧
    ((min (numRows ρ a b) (min (numCols ρ a b) (B (shape ρ a b) + d - 1)) : ℕ) : ℤ) - 2 ≤
      kappa d (shape ρ a b) ∧
    kappa d (shape ρ a b) ≤
      min (numRows ρ a b) (min (numCols ρ a b) (B (shape ρ a b) + d - 1)) := by
  have hρ0 : 0 ≤ ρ := (Real.sqrt_nonneg _).trans hρ
  have h0 : 0 < numRows ρ a b := (numRows_pos ha hb).2 ((Real.sqrt_le_left hρ0).1 hρ)
  refine ⟨exists_partition_one_rect (noFastSlow _ _ _) hd, ?_, kappa_le_min h0 d⟩
  obtain ⟨n, hn⟩ : ∃ n, n = min (numRows ρ a b) (numCols ρ a b) := ⟨_, rfl⟩
  have hline := le_lineCost_of_antidiag (F := shape ρ a b) (L := n - 2)
    (by have : numRows ρ a b = (shape ρ a b).colLen 0 := rfl
        omega)
    (antidiag_real ha hb hρ0 (hn ▸ min_le_left _ _) (hn ▸ min_le_right _ _))
  have h1 := kappa_lower (noFastSlow ρ a b) hd 1 (by unfold numRows numCols at hn; omega)
    (row_long_real ha hρ0) (col_long (row_long_real hb hρ0))
  have h2 : min (numRows ρ a b) (min (numCols ρ a b) (B (shape ρ a b) + d - 1)) ≤
      kappa d (shape ρ a b) + 2 * 1 := h1
  omega

end LatticeDisk.Radial
