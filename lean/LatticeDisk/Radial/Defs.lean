import LatticeDisk.Extremes.Sorted
import LatticeDisk.Ferrers.Shape

/-!
# Folded distances and the reduced shape of a disk

The strictly increasing enumeration of the folded distances, the two bounds `eq:folded-gaps`, and
the reduced Ferrers shape `D̃_ρ(a, b)`. Indices start at `0`, so the paper's `x_k` is
`foldedDist a (k - 1)`.
-/

namespace LatticeDisk.Radial

open Ferrers

/-- The step `h_x`: `1/2` for `a ∈ (0, 1/2)` and `1` for `a ∈ {0, 1/2}`. -/
noncomputable def step (a : ℝ) : ℝ := by
  classical exact if 0 < a ∧ a < 1 / 2 then 1 / 2 else 1

/-- The folded distances in increasing order, without repetition (`range_foldedDist`,
`foldedDist_strictMono`). Outside `[0, 1/2]` the value is a placeholder. -/
noncomputable def foldedDist (a : ℝ) (k : ℕ) : ℝ := by
  classical exact if 0 < a ∧ a < 1 / 2 then sortedDist a k else k + |a|

variable {a b ρ : ℝ}

lemma step_half (h : 0 < a ∧ a < 1 / 2) : step a = 1 / 2 := by simp only [step, if_pos h]
lemma step_one (h : ¬ (0 < a ∧ a < 1 / 2)) : step a = 1 := by simp only [step, if_neg h]
lemma step_pos (a : ℝ) : 0 < step a := by unfold step; split_ifs <;> norm_num
lemma step_ge (a : ℝ) : 1 / 2 ≤ step a := by unfold step; split_ifs <;> norm_num
lemma step_le (a : ℝ) : step a ≤ 1 := by unfold step; split_ifs <;> norm_num

lemma foldedDist_half (h : 0 < a ∧ a < 1 / 2) (k : ℕ) : foldedDist a k = sortedDist a k := by
  simp only [foldedDist, if_pos h]

lemma foldedDist_one (h : ¬ (0 < a ∧ a < 1 / 2)) (k : ℕ) : foldedDist a k = k + |a| := by
  simp only [foldedDist, if_neg h]

/-- `a ∈ {0, 1/2}` when `a ∈ [0, 1/2]` is not interior. -/
lemma eq_or_eq (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (h : ¬ (0 < a ∧ a < 1 / 2)) :
    a = 0 ∨ a = 1 / 2 := by
  rcases ha.1.eq_or_lt with h1 | h1
  · exact Or.inl h1.symm
  · exact Or.inr (le_antisymm ha.2 (not_lt.1 fun h2 => h ⟨h1, h2⟩))

theorem foldedDist_strictMono (a : ℝ) : StrictMono (foldedDist a) := by
  by_cases h : 0 < a ∧ a < 1 / 2
  · intro i j hij
    rw [foldedDist_half h, foldedDist_half h]
    exact sortedDist_strictMono h hij
  · intro i j hij
    rw [foldedDist_one h, foldedDist_one h]
    have : (i : ℝ) < j := by exact_mod_cast hij
    linarith

lemma foldedDist_nonneg (a : ℝ) (k : ℕ) : 0 ≤ foldedDist a k := by
  by_cases h : 0 < a ∧ a < 1 / 2
  · rw [foldedDist_half h]; exact sortedDist_nonneg ⟨h.1.le, h.2.le⟩ k
  · rw [foldedDist_one h]; positivity

lemma foldedDist_zero (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) : foldedDist a 0 = a := by
  by_cases h : 0 < a ∧ a < 1 / 2
  · rw [foldedDist_half h]; simpa using sortedDist_even a 0
  · rw [foldedDist_one h, abs_of_nonneg ha.1]; simp

theorem range_foldedDist (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Set.range (foldedDist a) = folded a := by
  by_cases h : 0 < a ∧ a < 1 / 2
  · ext x
    constructor
    · rintro ⟨k, rfl⟩
      rw [foldedDist_half h]
      exact sortedDist_mem_folded ha k
    · intro hx
      obtain ⟨i, -, hi⟩ := exists_sortedDist_eq_of_le (R := ⌈x⌉₊ + 1) (by omega) ha hx (by
        push_cast; linarith [Nat.le_ceil x])
      exact ⟨i, by rw [foldedDist_half h, hi]⟩
  · have h1 : foldedDist a = fun k : ℕ => (k : ℝ) + a := by
      ext k; rw [foldedDist_one h, abs_of_nonneg ha.1]
    rcases eq_or_eq ha h with rfl | rfl
    · rw [h1, folded_zero]
    · rw [h1, folded_half]

/-- `eq:folded-gaps`, first bound: `h (k - 1) ≤ x_k < h k` in the paper's numbering. -/
theorem foldedDist_bounds (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : ℕ) :
    step a * k ≤ foldedDist a k ∧ foldedDist a k < step a * (k + 1) := by
  by_cases h : 0 < a ∧ a < 1 / 2
  · rw [foldedDist_half h, step_half h]
    rcases Nat.even_or_odd' k with ⟨j, rfl | rfl⟩
    · rw [sortedDist_even]; push_cast; constructor <;> linarith [h.1, h.2]
    · rw [sortedDist_odd]; push_cast; constructor <;> linarith [h.1, h.2]
  · rw [foldedDist_one h, step_one h, abs_of_nonneg ha.1]
    constructor <;> linarith [ha.1, ha.2]

/-- `eq:folded-gaps`, second bound, equality case. -/
theorem foldedDist_gap_eq (i k : ℕ) (hk : step a = 1 ∨ Even k) :
    foldedDist a (i + k) - foldedDist a i = step a * k := by
  by_cases h : 0 < a ∧ a < 1 / 2
  · rw [foldedDist_half h, foldedDist_half h, step_half h]
    have hk' : Even k := hk.resolve_left (by rw [step_half h]; norm_num)
    obtain ⟨j, rfl⟩ := hk'
    unfold sortedDist
    rw [pow_add, pow_add, ← mul_pow]
    push_cast
    norm_num
    ring
  · rw [foldedDist_one h, foldedDist_one h, step_one h]
    push_cast; ring

/-- `eq:folded-gaps`, second bound, odd case. -/
theorem foldedDist_gap_odd (h : step a = 1 / 2) (i : ℕ) {k : ℕ} (hk : Odd k) :
    foldedDist a (i + k) - foldedDist a i ∈ Set.Ioo (((k : ℝ) - 1) / 2) (((k : ℝ) + 1) / 2) := by
  have h' : 0 < a ∧ a < 1 / 2 := by
    by_contra hc; rw [step_one hc] at h; norm_num at h
  rw [foldedDist_half h', foldedDist_half h']
  unfold sortedDist
  rw [pow_add, hk.neg_one_pow]
  push_cast
  rcases neg_one_pow_eq_or ℝ i with h1 | h1 <;> rw [h1] <;> constructor <;> linarith [h'.1, h'.2]

/-- **`eq:folded-gaps`** in the paper's numbering from `1`: `x_k = foldedDist a (k - 1)`. -/
theorem folded_gaps (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) {k : ℕ} (hk : 1 ≤ k) :
    (step a * ((k : ℝ) - 1) ≤ foldedDist a (k - 1) ∧ foldedDist a (k - 1) < step a * k) ∧
    ∀ i, 1 ≤ i →
      ((step a = 1 ∨ Even k) → foldedDist a (i + k - 1) - foldedDist a (i - 1) = step a * k) ∧
      ((step a = 1 / 2 ∧ Odd k) → foldedDist a (i + k - 1) - foldedDist a (i - 1) ∈
        Set.Ioo (((k : ℝ) - 1) / 2) (((k : ℝ) + 1) / 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk
  refine ⟨?_, fun i hi => ?_⟩
  · have := foldedDist_bounds ha k
    push_cast
    simpa using this
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h1 : i + 1 + (k + 1) - 1 = i + (k + 1) := by omega
    rw [h1, Nat.add_sub_cancel]
    exact ⟨foldedDist_gap_eq i (k + 1), fun h => foldedDist_gap_odd h.1 i h.2⟩

/-- `n` gaps of one sequence are at most `n + 1` gaps of another, in units of the steps. -/
lemma gap_compare (a b : ℝ) (i j n : ℕ) :
    (foldedDist a (i + n) - foldedDist a i) * step b ≤
      (foldedDist b (j + (n + 1)) - foldedDist b j) * step a := by
  have ha := step_pos a
  have hb := step_pos b
  rcases Nat.even_or_odd n with hn | hn
  · rw [foldedDist_gap_eq i n (Or.inr hn)]
    have h1 : step b * n ≤ foldedDist b (j + (n + 1)) - foldedDist b j := by
      have h2 := foldedDist_gap_eq (a := b) j n (Or.inr hn)
      have h3 := (foldedDist_strictMono b).monotone (show j + n ≤ j + (n + 1) by omega)
      linarith
    nlinarith
  · have hn' : Even (n + 1) := hn.add_one
    rw [foldedDist_gap_eq j (n + 1) (Or.inr hn')]
    have h1 : foldedDist a (i + n) - foldedDist a i ≤ step a * (n + 1 : ℕ) := by
      have h2 := foldedDist_gap_eq (a := a) i (n + 1) (Or.inr hn')
      have h3 := (foldedDist_strictMono a).monotone (show i + n ≤ i + (n + 1) by omega)
      linarith
    nlinarith

/-- `n + 1` gaps span at least `n` steps. -/
lemma gap_ge (a : ℝ) (i n : ℕ) :
    step a * n ≤ foldedDist a (i + (n + 1)) - foldedDist a i := by
  have h3 := (foldedDist_strictMono a).monotone (show i + n ≤ i + (n + 1) by omega)
  rcases Nat.even_or_odd n with hn | hn
  · have h2 := foldedDist_gap_eq (a := a) i n (Or.inr hn)
    linarith
  · have h2 := foldedDist_gap_eq (a := a) i (n + 1) (Or.inr hn.add_one)
    push_cast at h2
    linarith [step_pos a]

lemma half_le_foldedDist (a : ℝ) (k : ℕ) : (k : ℝ) / 2 - 1 / 2 ≤ foldedDist a k := by
  rcases k with _ | k
  · have := foldedDist_nonneg a 0; push_cast; linarith
  · have h1 := gap_ge a 0 k
    rw [zero_add] at h1
    have h2 := foldedDist_nonneg a 0
    have h3 := step_ge a
    have h4 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    push_cast
    nlinarith

/-! ### The reduced shape -/

/-- The cells of the reduced shape: `x_i² + y_j² ≤ ρ²`. -/
def cellSet (ρ a b : ℝ) : Set (ℕ × ℕ) :=
  {p | foldedDist a p.1 ^ 2 + foldedDist b p.2 ^ 2 ≤ ρ ^ 2}

lemma cellSet_finite (ρ a b : ℝ) : (cellSet ρ a b).Finite := by
  have key : ∀ (c : ℝ) (k : ℕ), foldedDist c k ^ 2 ≤ ρ ^ 2 → k ≤ ⌈2 * |ρ| + 1⌉₊ := by
    intro c k h
    have h1 := sq_le_sq.1 h
    rw [abs_of_nonneg (foldedDist_nonneg c k)] at h1
    have h2 := half_le_foldedDist c k
    have h3 : (k : ℝ) ≤ 2 * |ρ| + 1 := by linarith
    exact_mod_cast h3.trans (Nat.le_ceil _)
  refine ((Set.finite_Iic ⌈2 * |ρ| + 1⌉₊).prod (Set.finite_Iic ⌈2 * |ρ| + 1⌉₊)).subset ?_
  rintro ⟨i, j⟩ h
  have h' : foldedDist a i ^ 2 + foldedDist b j ^ 2 ≤ ρ ^ 2 := h
  exact ⟨key a i (by nlinarith [sq_nonneg (foldedDist b j)]),
    key b j (by nlinarith [sq_nonneg (foldedDist a i)])⟩

/-- The reduced shape `D̃_ρ(a, b)`. -/
noncomputable def shape (ρ a b : ℝ) : YoungDiagram where
  cells := (cellSet_finite ρ a b).toFinset
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨h1, h2⟩ h
    simp only [Set.Finite.coe_toFinset, cellSet, Set.mem_ofPred_eq] at h ⊢
    have h3 := pow_le_pow_left₀ (foldedDist_nonneg a i') ((foldedDist_strictMono a).monotone h1) 2
    have h4 := pow_le_pow_left₀ (foldedDist_nonneg b j') ((foldedDist_strictMono b).monotone h2) 2
    linarith

theorem mem_shape {i j : ℕ} :
    (i, j) ∈ shape ρ a b ↔ foldedDist a i ^ 2 + foldedDist b j ^ 2 ≤ ρ ^ 2 := by
  rw [← YoungDiagram.mem_cells]
  simp [shape, cellSet]

/-- The number `N` of distinct occupied row distances. -/
noncomputable def numRows (ρ a b : ℝ) : ℕ := (shape ρ a b).colLen 0

/-- The number `M` of distinct occupied column distances. -/
noncomputable def numCols (ρ a b : ℝ) : ℕ := (shape ρ a b).rowLen 0

lemma hasSize_shape (ρ a b : ℝ) : HasSize (shape ρ a b) (numRows ρ a b) (numCols ρ a b) :=
  ⟨rfl, rfl⟩

lemma shape_transpose (ρ a b : ℝ) : (shape ρ a b).transpose = shape ρ b a := by
  ext ⟨i, j⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose, Prod.swap_prod_mk,
    mem_shape, mem_shape, add_comm]

lemma colLen_shape (ρ a b : ℝ) (j : ℕ) : (shape ρ a b).colLen j = (shape ρ b a).rowLen j := by
  rw [← shape_transpose ρ b a, YoungDiagram.colLen_transpose]

lemma numRows_swap (ρ a b : ℝ) : numRows ρ b a = numCols ρ a b := colLen_shape ρ b a 0

lemma lt_numRows {i : ℕ} :
    i < numRows ρ a b ↔ foldedDist a i ^ 2 + foldedDist b 0 ^ 2 ≤ ρ ^ 2 := by
  rw [numRows, ← YoungDiagram.mem_iff_lt_colLen, mem_shape]

lemma lt_numCols {j : ℕ} :
    j < numCols ρ a b ↔ foldedDist a 0 ^ 2 + foldedDist b j ^ 2 ≤ ρ ^ 2 := by
  rw [numCols, ← YoungDiagram.mem_iff_lt_rowLen, mem_shape]

/-- `D_ρ(a, b)` is nonempty exactly when `a² + b² ≤ ρ²`; then the reduced shape is nonempty. -/
lemma numRows_pos (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 < numRows ρ a b ↔ a ^ 2 + b ^ 2 ≤ ρ ^ 2 := by
  rw [lt_numRows, foldedDist_zero ha, foldedDist_zero hb]

/-- `N` is the number of distinct folded distances of nonempty rows. -/
theorem numRows_eq_ncard (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    numRows ρ a b = {x ∈ folded a | ∃ y ∈ folded b, x ^ 2 + y ^ 2 ≤ ρ ^ 2}.ncard := by
  have h : {x ∈ folded a | ∃ y ∈ folded b, x ^ 2 + y ^ 2 ≤ ρ ^ 2} =
      foldedDist a '' (Finset.range (numRows ρ a b) : Set ℕ) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Finset.coe_range, Set.mem_Iio]
    rw [← range_foldedDist ha, ← range_foldedDist hb]
    constructor
    · rintro ⟨⟨i, rfl⟩, _, ⟨j, rfl⟩, h⟩
      refine ⟨i, lt_numRows.2 ?_, rfl⟩
      have := pow_le_pow_left₀ (foldedDist_nonneg b 0)
        ((foldedDist_strictMono b).monotone (Nat.zero_le j)) 2
      linarith
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i, rfl⟩, _, ⟨0, rfl⟩, lt_numRows.1 hi⟩
  rw [h, Set.ncard_image_of_injective _ (foldedDist_strictMono a).injective,
    Set.ncard_coe_finset, Finset.card_range]

end LatticeDisk.Radial
