import Mathlib

/-!
# Ferrers shapes and their invariants

A Ferrers shape is a Mathlib `YoungDiagram`: a finite lower set of cells `(i, j)`, here with both
indices starting at `0`. The paper's row length `λ_p` (rows numbered from `1`) is
`F.rowLen (p - 1)`, written `lam F p`; its conjugate `λ'_q` is `F.colLen (q - 1)`.
The number of rows `N` is `F.colLen 0` and the number of columns `M` is `F.rowLen 0`.
-/

namespace LatticeDisk.Ferrers

open Finset

/-- `F` has exactly `N` nonempty rows and `M` nonempty columns. -/
structure HasSize (F : YoungDiagram) (N M : ℕ) : Prop where
  rows : F.colLen 0 = N
  cols : F.rowLen 0 = M

/-- The paper's `λ_p`, with rows numbered from `1` (and `λ_p = 0` for `p > N`). -/
def lam (F : YoungDiagram) (p : ℕ) : ℕ := F.rowLen (p - 1)

/-- `r = #{λ_1, …, λ_N}`, the number of distinct row lengths. -/
def numLengths (F : YoungDiagram) : ℕ := ((Icc 1 (F.colLen 0)).image (lam F)).card

/-- `P_max = max_{1 ≤ p ≤ N} (p + λ_p)` (and `0` for the empty shape). -/
def Pmax (F : YoungDiagram) : ℕ := (Icc 1 (F.colLen 0)).sup fun p => p + lam F p

/-- `B = N + M + 1 - P_max`. The subtraction never truncates (`Pmax_add_B`). -/
def B (F : YoungDiagram) : ℕ := F.colLen 0 + F.rowLen 0 + 1 - Pmax F

/-- The geometric surplus `δ = B - r`, as an integer. -/
def delta (F : YoungDiagram) : ℤ := (B F : ℤ) - numLengths F

/-! ### Partitions and covers -/

/-- A full rectangle `S × T ⊆ A`. -/
def IsRect (A P : Finset (ℕ × ℕ)) : Prop := P ⊆ A ∧ ∃ S T : Finset ℕ, P = S ×ˢ T

/-- A subset of a single row of `A`. -/
def IsRowPiece (A P : Finset (ℕ × ℕ)) : Prop := P ⊆ A ∧ ∃ i, ∀ c ∈ P, c.1 = i

/-- A subset of a single column of `A`. -/
def IsColPiece (A P : Finset (ℕ × ℕ)) : Prop := P ⊆ A ∧ ∃ j, ∀ c ∈ P, c.2 = j

/-- The rectangles `Rs`, row pieces `Ls` and column pieces `Cs` cover `A`. -/
structure IsCover (A : Finset (ℕ × ℕ)) (Rs Ls Cs : List (Finset (ℕ × ℕ))) : Prop where
  rect : ∀ P ∈ Rs, IsRect A P
  row : ∀ P ∈ Ls, IsRowPiece A P
  col : ∀ P ∈ Cs, IsColPiece A P
  cover : ∀ c ∈ A, ∃ P ∈ Rs ++ Ls ++ Cs, c ∈ P

/-- A cover by pairwise disjoint pieces. -/
structure IsPartition (A : Finset (ℕ × ℕ)) (Rs Ls Cs : List (Finset (ℕ × ℕ))) : Prop
    extends IsCover A Rs Ls Cs where
  disjoint : (Rs ++ Ls ++ Cs).Pairwise Disjoint

/-- `d · r_rect + r_row + r_col`. -/
def cost (d : ℕ) (Rs Ls Cs : List (Finset (ℕ × ℕ))) : ℕ := d * Rs.length + Ls.length + Cs.length

/-- The rectangle-and-line partition number `κ_d(F)`. At `d = 0` it is `0` (`kappa_zero`), the
paper's convention. -/
noncomputable def kappa (d : ℕ) (F : YoungDiagram) : ℕ :=
  sInf {n | ∃ Rs Ls Cs, IsPartition F.cells Rs Ls Cs ∧ n = cost d Rs Ls Cs}

/-- The same minimum over covers, whose pieces may overlap. -/
noncomputable def kappaCover (d : ℕ) (F : YoungDiagram) : ℕ :=
  sInf {n | ∃ Rs Ls Cs, IsCover F.cells Rs Ls Cs ∧ n = cost d Rs Ls Cs}

/-! ### Packings -/

/-- A Schoenberg--Whitney packing of size `k`: rows `i_1 < ⋯ < i_k` and columns
`γ_1 > ⋯ > γ_k` with `(i_t, γ_t) ∈ F` and `(i_t, γ_{t-d}) ∉ F`. -/
structure IsPacking (d : ℕ) (F : YoungDiagram) (k : ℕ) (i γ : Fin k → ℕ) : Prop where
  strictMono : StrictMono i
  strictAnti : StrictAnti γ
  mem : ∀ t, (i t, γ t) ∈ F
  notMem : ∀ s t : Fin k, (t : ℕ) = s + d → (i t, γ s) ∉ F

/-- The packing number `μ_d(F)`: the largest size of a packing. -/
noncomputable def mu (d : ℕ) (F : YoungDiagram) : ℕ :=
  sSup {k | ∃ i γ, IsPacking d F k i γ}

/-! ### Dynamic program -/

theorem lt_colLen {F : YoungDiagram} {p j : ℕ} : p < F.colLen j ↔ j < F.rowLen p := by
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen]

/-- The dynamic program `C_d(p, q)` on the sub-shape of rows after the `p`-th and the first `q`
columns. The paper's `λ_{p+1}` is `F.rowLen p`, and its `p' = max {i ≤ N : λ_i ≥ q}` is
`F.colLen (q - 1)` (`isGreatest_colLen`). -/
def Cd (d : ℕ) (F : YoungDiagram) (p q : ℕ) : ℕ :=
  if _h : F.colLen 0 ≤ p ∨ q = 0 then 0
  else if _h' : F.rowLen p < q then Cd d F p (F.rowLen p)
  else min (1 + Cd d F (p + 1) q) (min (1 + Cd d F p (q - 1)) (d + Cd d F (F.colLen (q - 1)) q))
termination_by (F.colLen 0 - p) + q
decreasing_by
  all_goals first
    | omega
    | (have := (lt_colLen (F := F) (p := p) (j := q - 1)).2 (by omega); omega)

theorem isGreatest_colLen {F : YoungDiagram} {p q : ℕ} (hq : 0 < q) (hp : q ≤ F.rowLen p) :
    IsGreatest {i | 1 ≤ i ∧ i ≤ F.colLen 0 ∧ q ≤ lam F i} (F.colLen (q - 1)) := by
  have h0 : p < F.colLen (q - 1) := lt_colLen.2 (by omega)
  refine ⟨⟨by omega, F.colLen_anti _ _ (Nat.zero_le _), ?_⟩, ?_⟩
  · have := (lt_colLen (F := F) (p := F.colLen (q - 1) - 1) (j := q - 1)).1 (by omega)
    unfold lam
    omega
  · rintro i ⟨h1, -, h2⟩
    have := (lt_colLen (F := F) (p := i - 1) (j := q - 1)).2 (by unfold lam at h2; omega)
    omega

/-! ### Greedy recurrence -/

/-- The greedy recurrence for `d = m + 1`, in the paper's numbering from `1`: the value at `t` is
`(i_t, γ_t)`, with `i_0 = 0` and `γ_s = M + 1` for `s ≤ 0` (`t - m` truncates at `0`), and
`i_t = max (i_{t-1} + 1) (min {i : λ_i < γ_{t-d}})`, `γ_t = min (γ_{t-1} - 1) λ_{i_t}`.
The paper stops when no `i_t ≤ N` exists or `γ_t < 1`; here both appear as `γ_t = 0`. -/
noncomputable def greedy (m : ℕ) (F : YoungDiagram) : ℕ → ℕ × ℕ
  | 0 => (0, F.rowLen 0 + 1)
  | t + 1 =>
    let i := max ((greedy m F t).1 + 1) (sInf {i | 1 ≤ i ∧ lam F i < (greedy m F (t - m)).2})
    (i, min ((greedy m F t).2 - 1) (lam F i))

/-- One row of the greedy scan. `S` lists the pairs found so far, newest first. -/
def scanStep (m : ℕ) (F : YoungDiagram) (S : List (ℕ × ℕ)) (i : ℕ) : List (ℕ × ℕ) :=
  let γ := min ((S.getD 0 (0, F.rowLen 0 + 1)).2 - 1) (lam F i)
  if 1 ≤ γ ∧ lam F i < (S.getD m (0, F.rowLen 0 + 1)).2 then (i, γ) :: S else S

/-- The greedy sequence computed by a single pass over the `N` rows, each row costing two
lookups in the output so far, one row length, and a bounded number of comparisons. -/
def scan (m : ℕ) (F : YoungDiagram) (n : ℕ) : List (ℕ × ℕ) :=
  (List.range' 1 n).foldl (scanStep m F) []

/-! ### Shapes cut out by a threshold -/

/-- The Ferrers shape `{(i, j) : u_i + v_j ≤ T}` of two weakly increasing sequences. -/
noncomputable def sublevel {N M : ℕ} (u : Fin N → ℝ) (v : Fin M → ℝ) (hu : Monotone u)
    (hv : Monotone v) (T : ℝ) : YoungDiagram where
  cells := (univ.filter fun p : Fin N × Fin M => u p.1 + v p.2 ≤ T).image
    fun p => ((p.1 : ℕ), (p.2 : ℕ))
  isLowerSet := by
    rintro ⟨a, b⟩ ⟨a', b'⟩ ⟨h1, h2⟩ h
    simp only [coe_image, Set.mem_image, mem_coe, mem_filter, mem_univ, true_and, Prod.exists,
      Prod.mk.injEq] at h ⊢
    obtain ⟨i, j, hij, rfl, rfl⟩ := h
    simp only at h1 h2
    refine ⟨⟨a', h1.trans_lt i.2⟩, ⟨b', h2.trans_lt j.2⟩, ?_, rfl, rfl⟩
    exact (add_le_add (hu h1) (hv h2)).trans hij

theorem mem_sublevel {N M : ℕ} {u : Fin N → ℝ} {v : Fin M → ℝ} {hu : Monotone u}
    {hv : Monotone v} {T : ℝ} (i : Fin N) (j : Fin M) :
    ((i : ℕ), (j : ℕ)) ∈ sublevel u v hu hv T ↔ u i + v j ≤ T := by
  rw [← YoungDiagram.mem_cells]
  simp only [sublevel, mem_image, mem_filter, mem_univ, true_and, Prod.exists, Prod.mk.injEq]
  constructor
  · rintro ⟨i', j', h, h1, h2⟩
    rwa [← Fin.ext h1, ← Fin.ext h2]
  · exact fun h => ⟨i, j, h, rfl, rfl⟩

theorem hasSize_sublevel {N M : ℕ} {u : Fin N → ℝ} {v : Fin M → ℝ} {hu : Monotone u}
    {hv : Monotone v} {T : ℝ} (h1 : ∀ i, ∃ j, u i + v j ≤ T) (h2 : ∀ j, ∃ i, u i + v j ≤ T) :
    HasSize (sublevel u v hu hv T) N M := by
  have hsub : ∀ a b, (a, b) ∈ sublevel u v hu hv T → a < N ∧ b < M := by
    intro a b h
    rw [← YoungDiagram.mem_cells] at h
    simp only [sublevel, mem_image, mem_filter, mem_univ, true_and, Prod.exists,
      Prod.mk.injEq] at h
    obtain ⟨i, j, -, rfl, rfl⟩ := h
    exact ⟨i.2, j.2⟩
  constructor
  · refine eq_of_forall_lt_iff fun a => ?_
    rw [← YoungDiagram.mem_iff_lt_colLen]
    refine ⟨fun h => (hsub _ _ h).1, fun h => ?_⟩
    obtain ⟨j, hj⟩ := h1 ⟨a, h⟩
    exact YoungDiagram.up_left_mem _ le_rfl (Nat.zero_le _) ((mem_sublevel ⟨a, h⟩ j).2 hj)
  · refine eq_of_forall_lt_iff fun b => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen]
    refine ⟨fun h => (hsub _ _ h).2, fun h => ?_⟩
    obtain ⟨i, hi⟩ := h2 ⟨b, h⟩
    exact YoungDiagram.up_left_mem _ (Nat.zero_le _) le_rfl ((mem_sublevel i ⟨b, h⟩).2 hi)

end LatticeDisk.Ferrers
