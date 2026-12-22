import LatticeDisk.Radial.Reduction

/-!
# The real-radius counterexample of `thm:disk-reduction`(b)

`ρ = 3.02`, centre `(0.01, 0.01)`, row lengths `(7, 5, 5, 5, 5, 1, 1)`.
-/

namespace LatticeDisk.Radial

open Finset Ferrers

variable {F : YoungDiagram}

/-- Reading off a row length from the last cell in and the first cell out. -/
lemma rowLen_eq {ρ a b : ℝ} {i l : ℕ} (h1 : foldedDist a i ^ 2 + foldedDist b l ^ 2 ≤ ρ ^ 2)
    (h2 : ρ ^ 2 < foldedDist a i ^ 2 + foldedDist b (l + 1) ^ 2) :
    (shape ρ a b).rowLen i = l + 1 := by
  have h3 := lt_rowLen.2 h1
  have h4 := mt lt_rowLen.1 (not_le.2 h2)
  omega

lemma numLengths_of_table {N : ℕ} (hN : F.colLen 0 = N) (g : ℕ → ℕ)
    (h : ∀ p ∈ Icc 1 N, lam F p = g p) : numLengths F = ((Icc 1 N).image g).card := by
  unfold numLengths
  rw [hN]
  exact congrArg card (image_congr h)

lemma Pmax_of_table {N : ℕ} (hN : F.colLen 0 = N) (g : ℕ → ℕ)
    (h : ∀ p ∈ Icc 1 N, lam F p = g p) : Pmax F = (Icc 1 N).sup fun p => p + g p := by
  unfold Pmax
  rw [hN]
  exact sup_congr rfl fun p hp => by rw [h p hp]

/-- The reduced shape of `D_{3.02}(0.01, 0.01)`. -/
noncomputable def exShape : YoungDiagram := shape (302 / 100) (1 / 100) (1 / 100)

lemma ex_dist (k : ℕ) : foldedDist (1 / 100) (2 * k) = k + 1 / 100 ∧
    foldedDist (1 / 100) (2 * k + 1) = k + 1 - 1 / 100 := by
  have h : (0 : ℝ) < 1 / 100 ∧ (1 / 100 : ℝ) < 1 / 2 := by norm_num
  rw [foldedDist_half h, foldedDist_half h, sortedDist_even, sortedDist_odd]
  exact ⟨rfl, rfl⟩

/-- The row lengths `(7, 5, 5, 5, 5, 1, 1)`. -/
theorem ex_rowLen : exShape.colLen 0 = 7 ∧ exShape.rowLen 0 = 7 ∧ exShape.rowLen 1 = 5 ∧
    exShape.rowLen 2 = 5 ∧ exShape.rowLen 3 = 5 ∧ exShape.rowLen 4 = 5 ∧ exShape.rowLen 5 = 1 ∧
    exShape.rowLen 6 = 1 := by
  have e0 := (ex_dist 0).1
  have e1 := (ex_dist 0).2
  have e2 := (ex_dist 1).1
  have e3 := (ex_dist 1).2
  have e4 := (ex_dist 2).1
  have e5 := (ex_dist 2).2
  have e6 := (ex_dist 3).1
  have e7 := (ex_dist 3).2
  norm_num at e0 e1 e2 e3 e4 e5 e6 e7
  have h0 : exShape.rowLen 0 = 7 := by
    refine rowLen_eq (l := 6) ?_ ?_ <;> norm_num [e0, e6, e7]
  refine ⟨?_, h0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold exShape at *; rw [colLen_shape, h0]
  · refine rowLen_eq (l := 4) ?_ ?_ <;> norm_num [e1, e4, e5]
  · refine rowLen_eq (l := 4) ?_ ?_ <;> norm_num [e2, e4, e5]
  · refine rowLen_eq (l := 4) ?_ ?_ <;> norm_num [e3, e4, e5]
  · refine rowLen_eq (l := 4) ?_ ?_ <;> norm_num [e4, e5]
  · refine rowLen_eq (l := 0) ?_ ?_ <;> norm_num [e5, e0, e1]
  · refine rowLen_eq (l := 0) ?_ ?_ <;> norm_num [e6, e0, e1]

lemma ex_lam : ∀ p ∈ Icc 1 7, lam exShape p = if p = 1 then 7 else if p ≤ 5 then 5 else 1 := by
  obtain ⟨-, h0, h1, h2, h3, h4, h5, h6⟩ := ex_rowLen
  intro p hp
  rw [mem_Icc] at hp
  unfold lam
  obtain ⟨hp1, hp2⟩ := hp
  interval_cases p <;> simp [*]

theorem ex_invariants : numLengths exShape = 3 ∧ Pmax exShape = 10 ∧ B exShape = 5 ∧
    delta exShape = 2 := by
  have h := ex_rowLen
  have h1 : numLengths exShape = 3 := by
    rw [numLengths_of_table h.1 _ ex_lam]; decide
  have h2 : Pmax exShape = 10 := by
    rw [Pmax_of_table h.1 _ ex_lam]; decide
  have h3 : B exShape = 5 := by unfold B; rw [h2, h.1, h.2.1]
  exact ⟨h1, h2, h3, by unfold delta; rw [h1, h3]; rfl⟩

lemma ex_upper (d : ℕ) : kappa d exShape ≤ d + 2 := by
  obtain ⟨h, h0, h1, h2, h3, h4, h5, h6⟩ := ex_rowLen
  have hc : exShape.colLen (5 - 1) = 5 := by
    have := colLen_shape (302 / 100) (1 / 100) (1 / 100) 4
    exact this.trans h4
  have p0 : HasPart d exShape 5 0 0 0 := by
    have := hasPart_line d exShape 5 0 (Nat.zero_le _)
    rwa [lineCost, C_zero_right] at this
  have p1 : HasPart d exShape 5 5 1 0 := (p0.col).shrink (by omega) (by omega)
  have p2 : HasPart d exShape 1 5 (1 + d) 1 := by
    refine HasPart.rect (by omega) (by omega) ?_
    rwa [hc]
  have p3 : HasPart d exShape 1 7 (1 + d) 1 := p2.shrink (by omega) (by omega)
  obtain ⟨Rs, Ls, Cs, h7, -, h8⟩ := p3.row
  have hreg : region exShape 0 7 = exShape.cells := by
    ext c
    rw [mem_region, YoungDiagram.mem_cells, ← Prod.mk.eta (p := c), YoungDiagram.mem_iff_lt_rowLen]
    have := exShape.rowLen_anti 0 c.1 (Nat.zero_le _)
    simp only
    omega
  rw [hreg] at h7
  exact (kappa_le_of_cover h7.toIsCover).trans (by omega)

lemma ex_mem {i j : ℕ} : (i, j) ∈ exShape ↔ j < exShape.rowLen i := YoungDiagram.mem_iff_lt_rowLen

/-- The packings of the paper, with indices from `0`. -/
lemma ex_packings :
    IsPacking 2 exShape 4 ![0, 1, 2, 5] ![6, 4, 3, 0] ∧
    IsPacking 3 exShape 5 ![0, 1, 2, 3, 5] ![6, 4, 3, 2, 0] ∧
    IsPacking 4 exShape 6 ![0, 1, 2, 3, 4, 5] ![6, 4, 3, 2, 1, 0] := by
  obtain ⟨h, h0, h1, h2, h3, h4, h5, h6⟩ := ex_rowLen
  refine ⟨⟨by decide, by unfold StrictAnti; decide, ?_, ?_⟩,
    ⟨by decide, by unfold StrictAnti; decide, ?_, ?_⟩,
    ⟨by decide, by unfold StrictAnti; decide, ?_, ?_⟩⟩
  all_goals first
    | (intro t; rw [ex_mem]; fin_cases t <;> simp [*])
    | (intro s t hst; rw [ex_mem]
       fin_cases s <;> fin_cases t <;> first | exact absurd hst (by decide) | simp [*])

/-- **Theorem `thm:disk-reduction`(b).** At `ρ = 3.02` and `(a, b) = (0.01, 0.01)` the row lengths
are `(7, 5, 5, 5, 5, 1, 1)`, `min (N, M, B + d - 1)` is `6, 7, 7` for `d = 2, 3, 4`, and
`κ_d = 4, 5, 6`. -/
theorem real_radius_counterexample :
    (numRows (302 / 100) (1 / 100) (1 / 100) = 7 ∧ numCols (302 / 100) (1 / 100) (1 / 100) = 7 ∧
      (List.range 7).map exShape.rowLen = [7, 5, 5, 5, 5, 1, 1]) ∧
    (numLengths exShape = 3 ∧ Pmax exShape = 10 ∧ B exShape = 5 ∧ delta exShape = 2) ∧
    (min 7 (min 7 (B exShape + 2 - 1)) = 6 ∧ min 7 (min 7 (B exShape + 3 - 1)) = 7 ∧
      min 7 (min 7 (B exShape + 4 - 1)) = 7) ∧
    (kappa 2 exShape = 4 ∧ kappa 3 exShape = 5 ∧ kappa 4 exShape = 6) := by
  obtain ⟨h, h0, h1, h2, h3, h4, h5, h6⟩ := ex_rowLen
  obtain ⟨p2, p3, p4⟩ := ex_packings
  have hB := ex_invariants.2.2.1
  refine ⟨⟨h, h0, by simp [List.range_succ, *]⟩, ex_invariants, by rw [hB]; decide,
    le_antisymm (ex_upper 2) p2.le_kappa, le_antisymm (ex_upper 3) p3.le_kappa,
    le_antisymm (ex_upper 4) p4.le_kappa⟩

lemma ex_centre : (1 / 100 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := by constructor <;> norm_num

/-- The generic ranks for `m = 1, 2, 3` are `4, 5, 6`, over every extension of `ℚ(a, b)`. -/
theorem counterexample_generic (L : Type*) [Field L]
    [Algebra (centreField (1 / 100) (1 / 100)) L] :
    IsGenericRank L 1 (302 / 100) (1 / 100) (1 / 100) 4 ∧
    IsGenericRank L 2 (302 / 100) (1 / 100) (1 / 100) 5 ∧
    IsGenericRank L 3 (302 / 100) (1 / 100) (1 / 100) 6 := by
  have h := fun m => isGenericRank_kappa L ex_centre ex_centre m (302 / 100)
  obtain ⟨k1, k2, k3⟩ := real_radius_counterexample.2.2.2
  exact ⟨k1 ▸ h 1, k2 ▸ h 2, k3 ▸ h 3⟩

/-- `ℚ(0.01, 0.01) = ℚ`, so the previous statement covers `L = ℚ`, as in the paper. -/
theorem counterexample_generic_rat :
    ∃ _ : Algebra (centreField (1 / 100) (1 / 100)) ℚ,
      IsGenericRank ℚ 1 (302 / 100) (1 / 100) (1 / 100) 4 ∧
      IsGenericRank ℚ 2 (302 / 100) (1 / 100) (1 / 100) 5 ∧
      IsGenericRank ℚ 3 (302 / 100) (1 / 100) (1 / 100) 6 := by
  have h : centreField (1 / 100) (1 / 100) ≤ ⊥ := by
    rw [IntermediateField.adjoin_le_iff]
    intro x hx
    have hx' : x = 1 / 100 := by simpa using hx
    rw [hx', SetLike.mem_coe, IntermediateField.mem_bot]
    exact ⟨1 / 100, by simp⟩
  let i : Algebra (centreField (1 / 100) (1 / 100)) ℚ :=
    (((IntermediateField.botEquiv ℚ ℝ).toAlgHom.comp
      (IntermediateField.inclusion h)).toRingHom).toAlgebra
  exact ⟨i, counterexample_generic ℚ⟩

end LatticeDisk.Radial
