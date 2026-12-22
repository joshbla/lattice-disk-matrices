import LatticeDisk.Ferrers.Duality

/-!
# A shape with `B + 1 = 7` and `κ_2 = 4` (Section 5)
-/

namespace LatticeDisk.Ferrers

/-- The shape `(10⁵, 5⁵)`. -/
def tenFive : YoungDiagram where
  cells := Finset.range 5 ×ˢ Finset.range 10 ∪ Finset.range 10 ×ˢ Finset.range 5
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨c, d⟩ ⟨h1, h2⟩ h
    simp only [Finset.coe_union, Finset.coe_product, Finset.coe_range, Set.mem_union, Set.mem_prod,
      Set.mem_Iio] at h1 h2 h ⊢
    omega

lemma mem_tenFive {i j : ℕ} : (i, j) ∈ tenFive ↔ (i < 5 ∧ j < 10) ∨ (i < 10 ∧ j < 5) := by
  show (i, j) ∈ Finset.range 5 ×ˢ Finset.range 10 ∪ Finset.range 10 ×ˢ Finset.range 5 ↔ _
  simp

lemma rowLen_tenFive (i : ℕ) :
    tenFive.rowLen i = if i < 5 then 10 else if i < 10 then 5 else 0 := by
  have h : ∀ j, j < tenFive.rowLen i ↔ j < if i < 5 then 10 else if i < 10 then 5 else 0 := by
    intro j
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_tenFive]
    split_ifs <;> omega
  exact le_antisymm (not_lt.1 fun h' => lt_irrefl _ ((h _).1 h'))
    (not_lt.1 fun h' => lt_irrefl _ ((h _).2 h'))

lemma colLen_tenFive : tenFive.colLen 0 = 10 := by
  have h : ∀ i, i < tenFive.colLen 0 ↔ i < 10 := by
    intro i
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_tenFive]
    omega
  exact le_antisymm (not_lt.1 fun h' => lt_irrefl _ ((h _).1 h'))
    (not_lt.1 fun h' => lt_irrefl _ ((h _).2 h'))

/-- Section 5: the shape with five rows of length `10` and five of length `5` has `B + 1 = 7`, but
`κ_2 = 4`, attained by two rectangles. So `κ_2` is well below `min(N, M, B + 1) = 7`. -/
theorem tenFive_example :
    tenFive.rowLens = List.replicate 5 10 ++ List.replicate 5 5 ∧ B tenFive + 1 = 7 ∧
      min (tenFive.colLen 0) (min (tenFive.rowLen 0) (B tenFive + 2 - 1)) = 7 ∧
      kappa 2 tenFive = 4 ∧
      ∃ P Q : Finset (ℕ × ℕ), IsPartition tenFive.cells [P, Q] [] [] ∧ cost 2 [P, Q] [] [] = 4 := by
  have hB : B tenFive = 6 := by
    have : lam tenFive = fun p => if p - 1 < 5 then 10 else if p - 1 < 10 then 5 else 0 := by
      funext p; exact rowLen_tenFive _
    rw [B, Pmax, colLen_tenFive, rowLen_tenFive, this]
    decide
  have hP : IsPartition tenFive.cells
      [Finset.range 10 ×ˢ Finset.range 5, Finset.range 5 ×ˢ Finset.Ico 5 10] [] [] := by
    refine { rect := ?_, row := by simp, col := by simp, cover := ?_, disjoint := ?_ }
    · intro P hP
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hP
      rcases hP with rfl | rfl
      · exact ⟨by decide +kernel, _, _, rfl⟩
      · exact ⟨by decide +kernel, _, _, rfl⟩
    · decide +kernel
    · simp only [List.append_nil, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, false_imp_iff, implies_true, List.Pairwise.nil, and_true]
      decide +kernel
  refine ⟨?_, by omega, by rw [colLen_tenFive, rowLen_tenFive, hB]; decide, ?_, _, _, hP, rfl⟩
  · have : tenFive.rowLen = fun i => if i < 5 then 10 else if i < 10 then 5 else 0 :=
      funext rowLen_tenFive
    rw [YoungDiagram.rowLens, colLen_tenFive, this]
    decide
  · refine le_antisymm (kappa_le_of_cover hP.toIsCover) ?_
    have hp : IsPacking 2 tenFive 4 ![0, 1, 5, 6] ![9, 8, 4, 3] :=
      { strictMono := by decide
        strictAnti := by decide
        mem := by intro t; fin_cases t <;> exact mem_tenFive.2 (by decide)
        notMem := by
          intro s t h
          rw [mem_tenFive]
          revert h
          revert s t
          decide }
    exact hp.le_kappa

end LatticeDisk.Ferrers
