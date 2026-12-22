import LatticeDisk.Support.Fillings

/-!
# Zero-fill elimination on nested patterns (`prop:elimination`, part (a) and the order in (b))

The pattern of an `n × n` matrix is a set `Z` of positions in `Fin n × Fin n`. Elimination is run on
the full index set: a step replaces `A` by its Schur complement update, which zeroes the pivot row
and column, and deletes the pivot row and column from the structural pattern.
-/

open Matrix

namespace LatticeDisk

section Pattern

variable {α β : Type*}

/-- The row supports form a chain under inclusion. -/
def Nested (Z : Set (α × β)) : Prop :=
  ∀ i i', (∀ j, (i, j) ∈ Z → (i', j) ∈ Z) ∨ (∀ j, (i', j) ∈ Z → (i, j) ∈ Z)

/-- The structural support size `ℓ(i)` of row `i`. -/
noncomputable def rowLen (Z : Set (α × β)) (i : α) : ℕ := {j | (i, j) ∈ Z}.ncard

/-- The structural support size of column `j`. -/
noncomputable def colLen (Z : Set (α × β)) (j : β) : ℕ := {i | (i, j) ∈ Z}.ncard

/-- Pivoting on `(i, j)` creates no structural fill: every position `(r, c)` that receives an update
`A r j * A i c / A i j` is already in the pattern. -/
def NoFill (Z : Set (α × β)) (i : α) (j : β) : Prop :=
  ∀ r c, r ≠ i → c ≠ j → (r, j) ∈ Z → (i, c) ∈ Z → (r, c) ∈ Z

/-- The zero-fill rule `ℓ(i) = min {ℓ(r) : (r, j) ∈ Z}` at a position `(i, j) ∈ Z`. -/
def Eligible (Z : Set (α × β)) (i : α) (j : β) : Prop :=
  (i, j) ∈ Z ∧ IsLeast (rowLen Z '' {r | (r, j) ∈ Z}) (rowLen Z i)

/-- The pattern left after deleting row `i` and column `j`. -/
def deleteLines (Z : Set (α × β)) (i : α) (j : β) : Set (α × β) :=
  {p | p ∈ Z ∧ p.1 ≠ i ∧ p.2 ≠ j}

/-- The number of multiply-subtract updates scheduled by a pivot at `(i, j)`. -/
noncomputable def updates (Z : Set (α × β)) (i : α) (j : β) : ℕ :=
  {r | r ≠ i ∧ (r, j) ∈ Z}.ncard * {c | c ≠ j ∧ (i, c) ∈ Z}.ncard

lemma Nested.subset_of_rowLen_le [Finite β] {Z : Set (α × β)} (hZ : Nested Z) {i r : α}
    (h : rowLen Z i ≤ rowLen Z r) {c : β} (hc : (i, c) ∈ Z) : (r, c) ∈ Z := by
  rcases hZ i r with h1 | h1
  · exact h1 c hc
  · have h2 : {j | (r, j) ∈ Z} = {j | (i, j) ∈ Z} :=
      Set.eq_of_subset_of_ncard_le (fun j hj => h1 j hj) h (Set.toFinite _)
    exact h2.ge hc

lemma Nested.subset_of_ncard_le' {Z : Set (α × β)} (hZ : Nested Z) (hfin : Z.Finite) {i r : α}
    (h : {j | (i, j) ∈ Z}.ncard ≤ {j | (r, j) ∈ Z}.ncard) {c : β} (hc : (i, c) ∈ Z) :
    (r, c) ∈ Z := by
  rcases hZ i r with h1 | h1
  · exact h1 c hc
  · have h2 : {j | (r, j) ∈ Z} = {j | (i, j) ∈ Z} :=
      Set.eq_of_subset_of_ncard_le (fun j hj => h1 j hj) h
        ((hfin.image Prod.snd).subset fun j hj => ⟨(i, j), hj, rfl⟩)
    exact h2.ge hc

/-- `prop:elimination`(a), first claim: a pivot in the pattern creates no fill if and only if its
row is shortest among the rows meeting its column. -/
theorem noFill_iff [Finite β] {Z : Set (α × β)} (hZ : Nested Z) {i : α} {j : β}
    (hij : (i, j) ∈ Z) :
    NoFill Z i j ↔ IsLeast (rowLen Z '' {r | (r, j) ∈ Z}) (rowLen Z i) := by
  constructor
  · intro h
    refine ⟨⟨i, hij, rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    refine Set.ncard_le_ncard (fun c hc => ?_) (Set.toFinite _)
    by_cases h1 : r = i
    · subst h1; exact hc
    · by_cases h2 : c = j
      · subst h2; exact hr
      · exact h r c h1 h2 hr hc
  · intro h r c _ _ hr hc
    exact hZ.subset_of_rowLen_le (h.2 ⟨r, hr, rfl⟩) hc

/-- `prop:elimination`(a): deleting the pivot row and column preserves nesting. -/
theorem Nested.deleteLines {Z : Set (α × β)} (hZ : Nested Z) (i : α) (j : β) :
    Nested (deleteLines Z i j) := by
  intro r r'
  by_cases h : r = i
  · left; rintro c ⟨-, h1, -⟩; exact absurd h h1
  by_cases h' : r' = i
  · right; rintro c ⟨-, h1, -⟩; exact absurd h' h1
  rcases hZ r r' with h1 | h1
  · left; rintro c ⟨h2, -, h3⟩; exact ⟨h1 c h2, h', h3⟩
  · right; rintro c ⟨h2, -, h3⟩; exact ⟨h1 c h2, h, h3⟩

/-- Every submatrix of a lattice disk matrix has a nested pattern. -/
theorem nested_disk (ρ a b : ℝ) (e : α → ℤ) (f : β → ℤ) :
    Nested {p : α × β | (e p.1, f p.2) ∈ support ρ a b} := by
  intro i i'
  rcases le_total (((e i' : ℝ) - a) ^ 2) (((e i : ℝ) - a) ^ 2) with h | h
  · left; intro j hj
    have : ((e i : ℝ) - a) ^ 2 + ((f j : ℝ) - b) ^ 2 ≤ ρ ^ 2 := hj
    show ((e i' : ℝ) - a) ^ 2 + ((f j : ℝ) - b) ^ 2 ≤ ρ ^ 2
    linarith
  · right; intro j hj
    have : ((e i' : ℝ) - a) ^ 2 + ((f j : ℝ) - b) ^ 2 ≤ ρ ^ 2 := hj
    show ((e i : ℝ) - a) ^ 2 + ((f j : ℝ) - b) ^ 2 ≤ ρ ^ 2
    linarith

end Pattern

/-! ### The elimination process -/

section Process

variable {n : ℕ} {F : Type*} [Field F]

/-- One elimination step with pivot `(i, j)`. -/
def schurStep (A : Matrix (Fin n) (Fin n) F) (i j : Fin n) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun r c => A r c - A r j / A i j * A i c

/-- The matrix after `k` steps with pivots `piv 0, piv 1, …`. -/
def elimMat (A : Matrix (Fin n) (Fin n) F) (piv : ℕ → Fin n × Fin n) :
    ℕ → Matrix (Fin n) (Fin n) F
  | 0 => A
  | k + 1 => schurStep (elimMat A piv k) (piv k).1 (piv k).2

/-- The structural pattern after `k` steps. -/
def elimPat (Z : Set (Fin n × Fin n)) (piv : ℕ → Fin n × Fin n) : ℕ → Set (Fin n × Fin n)
  | 0 => Z
  | k + 1 => deleteLines (elimPat Z piv k) (piv k).1 (piv k).2

/-- Step `k` pivots on a numerically nonzero cell satisfying the zero-fill rule in the current
structural pattern. -/
def ValidStep (A : Matrix (Fin n) (Fin n) F) (Z : Set (Fin n × Fin n))
    (piv : ℕ → Fin n × Fin n) (k : ℕ) : Prop :=
  elimMat A piv k (piv k).1 (piv k).2 ≠ 0 ∧ Eligible (elimPat Z piv k) (piv k).1 (piv k).2

variable {A : Matrix (Fin n) (Fin n) F} {Z : Set (Fin n × Fin n)} {piv : ℕ → Fin n × Fin n}

lemma elimMat_succ (A : Matrix (Fin n) (Fin n) F) (piv : ℕ → Fin n × Fin n) (k : ℕ)
    (r c : Fin n) : elimMat A piv (k + 1) r c = elimMat A piv k r c -
      elimMat A piv k r (piv k).2 / elimMat A piv k (piv k).1 (piv k).2 *
        elimMat A piv k (piv k).1 c := rfl

lemma mem_elimPat {k : ℕ} {p : Fin n × Fin n} : p ∈ elimPat Z piv k ↔
    p ∈ Z ∧ ∀ t < k, p.1 ≠ (piv t).1 ∧ p.2 ≠ (piv t).2 := by
  induction k with
  | zero => simp [elimPat]
  | succ k ih =>
    rw [elimPat, deleteLines, Set.mem_ofPred_eq, ih]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨h1, fun t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h | rfl
      exacts [h2 t h, h3]
    · rintro ⟨h1, h2⟩
      exact ⟨⟨h1, fun t ht => h2 t (by omega)⟩, h2 k (by omega)⟩

lemma nested_elimPat (hZ : Nested Z) (piv : ℕ → Fin n × Fin n) (k : ℕ) :
    Nested (elimPat Z piv k) := by
  induction k with
  | zero => exact hZ
  | succ k ih => exact ih.deleteLines _ _

lemma elimMat_row_zero {t : ℕ} (ht : elimMat A piv t (piv t).1 (piv t).2 ≠ 0) {k : ℕ}
    (hk : t < k) (c : Fin n) : elimMat A piv k (piv t).1 c = 0 := by
  induction k, hk using Nat.le_induction generalizing c with
  | base => rw [Nat.succ_eq_add_one, elimMat_succ, div_self ht]; ring
  | succ k hk ih => rw [elimMat_succ, ih, ih]; ring

lemma elimMat_col_zero {t : ℕ} (ht : elimMat A piv t (piv t).1 (piv t).2 ≠ 0) {k : ℕ}
    (hk : t < k) (r : Fin n) : elimMat A piv k r (piv t).2 = 0 := by
  induction k, hk using Nat.le_induction generalizing r with
  | base => rw [Nat.succ_eq_add_one, elimMat_succ, div_mul_cancel₀ _ ht, sub_self]
  | succ k hk ih => rw [elimMat_succ, ih, ih]; ring

/-- The matrix stays supported in the structural pattern. -/
lemma elimMat_support (hZ : Nested Z) (hA : ∀ i j, A i j ≠ 0 → (i, j) ∈ Z) {k : ℕ}
    (hv : ∀ t < k, ValidStep A Z piv t) (r c : Fin n) (h : elimMat A piv k r c ≠ 0) :
    (r, c) ∈ elimPat Z piv k := by
  induction k generalizing r c with
  | zero => exact hA r c h
  | succ k ih =>
    have ih := ih fun t ht => hv t (by omega)
    obtain ⟨h0, h1⟩ := hv k (by omega)
    have hr : r ≠ (piv k).1 := by
      rintro rfl; exact h (elimMat_row_zero h0 (Nat.lt_succ_self k) c)
    have hc : c ≠ (piv k).2 := by
      rintro rfl; exact h (elimMat_col_zero h0 (Nat.lt_succ_self k) r)
    refine ⟨?_, hr, hc⟩
    by_cases h2 : elimMat A piv k r c = 0
    · rw [elimMat_succ, h2, zero_sub, neg_ne_zero] at h
      exact (noFill_iff (nested_elimPat hZ piv k) h1.1).2 h1.2 r c hr hc
        (ih _ _ (div_ne_zero_iff.1 (left_ne_zero_of_mul h)).1) (ih _ _ (right_ne_zero_of_mul h))
    · exact ih _ _ h2

/-- Rows change by combinations of the original pivot rows. -/
lemma elimMat_sub_mem_span (A : Matrix (Fin n) (Fin n) F) (piv : ℕ → Fin n × Fin n) (k : ℕ)
    (r : Fin n) : elimMat A piv k r - A r ∈
      Submodule.span F ((fun t => A (piv t).1) '' Set.Iio k) := by
  induction k generalizing r with
  | zero => simp [elimMat]
  | succ k ih =>
    have hmono : Submodule.span F ((fun t => A (piv t).1) '' Set.Iio k) ≤
        Submodule.span F ((fun t => A (piv t).1) '' Set.Iio (k + 1)) :=
      Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ k)))
    have h1 : A (piv k).1 ∈ Submodule.span F ((fun t => A (piv t).1) '' Set.Iio (k + 1)) :=
      Submodule.subset_span ⟨k, Nat.lt_succ_self k, rfl⟩
    have h2 : elimMat A piv k (piv k).1 ∈
        Submodule.span F ((fun t => A (piv t).1) '' Set.Iio (k + 1)) := by
      have := Submodule.add_mem _ (hmono (ih (piv k).1)) h1
      simpa using this
    have h3 : elimMat A piv (k + 1) r - A r = (elimMat A piv k r - A r) -
        (elimMat A piv k r (piv k).2 / elimMat A piv k (piv k).1 (piv k).2) •
          elimMat A piv k (piv k).1 := by
      ext c
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, elimMat_succ]
      ring
    rw [h3]
    exact Submodule.sub_mem _ (hmono (ih r)) (Submodule.smul_mem _ _ h2)

/-- `prop:elimination`(a), no breakdown: if `A` is nonsingular, then after any `k < n` steps that
followed the rule there is again a numerically nonzero cell satisfying it. -/
theorem exists_validStep (hZ : Nested Z) (hA : ∀ i j, A i j ≠ 0 → (i, j) ∈ Z) (hu : IsUnit A)
    {k : ℕ} (hk : k < n) (hv : ∀ t < k, ValidStep A Z piv t) :
    ∃ i j, elimMat A piv k i j ≠ 0 ∧ Eligible (elimPat Z piv k) i j := by
  classical
  let live : Finset (Fin n) := Finset.univ \ (Finset.range k).image fun t => (piv t).1
  have hlive : live.Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin]
    have := Finset.card_image_le (s := Finset.range k) (f := fun t => (piv t).1)
    rw [Finset.card_range] at this
    omega
  obtain ⟨i, hi, hmin⟩ := live.exists_min_image (rowLen (elimPat Z piv k)) hlive
  have hne : elimMat A piv k i ≠ 0 := by
    intro h0
    have h1 := elimMat_sub_mem_span A piv k i
    rw [h0, zero_sub, Submodule.neg_mem_iff] at h1
    have hli : LinearIndependent F A.row := Matrix.linearIndependent_rows_iff_isUnit.2 hu
    have h2 : (fun t => A (piv t).1) '' Set.Iio k = A.row '' ((fun t => (piv t).1) '' Set.Iio k) := by
      rw [Set.image_image]; rfl
    rw [h2] at h1
    refine hli.notMem_span_image (x := i) (fun h3 => ?_) h1
    obtain ⟨t, ht, h4⟩ := h3
    exact (Finset.mem_sdiff.1 hi).2 (Finset.mem_image.2 ⟨t, Finset.mem_range.2 ht, h4⟩)
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  have hmem := elimMat_support hZ hA hv i j hj
  refine ⟨i, j, hj, hmem, ⟨i, hmem, rfl⟩, ?_⟩
  rintro _ ⟨r, hr, rfl⟩
  refine hmin r (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, fun h => ?_⟩)
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
  exact ((mem_elimPat.1 hr).2 t (Finset.mem_range.1 ht)).1 rfl

lemma elimMat_telescope (A : Matrix (Fin n) (Fin n) F) (piv : ℕ → Fin n × Fin n) (k : ℕ)
    (r c : Fin n) : A r c = (∑ t ∈ Finset.range k,
      elimMat A piv t r (piv t).2 / elimMat A piv t (piv t).1 (piv t).2 *
        elimMat A piv t (piv t).1 c) + elimMat A piv k r c := by
  induction k with
  | zero => simp [elimMat]
  | succ k ih => rw [Finset.sum_range_succ, elimMat_succ, ih]; ring

/-- `prop:elimination`(a), factorisation: a complete run following the rule gives `P A Q = L U`, with
`L` unit lower triangular, `U` upper triangular, and no fill:
`supp(L - I) ∪ supp(U) ⊆ supp(P A Q)`. -/
theorem elimination_LU (hZ : Nested Z) (hA : IsFilling Z A) (hv : ∀ t < n, ValidStep A Z piv t) :
    ∃ (σ τ : Equiv.Perm (Fin n)) (L U : Matrix (Fin n) (Fin n) F),
      (∀ k : Fin n, piv k = (σ k, τ k)) ∧ A.submatrix σ τ = L * U ∧
      (∀ i, L i i = 1) ∧ (∀ i j, i < j → L i j = 0) ∧ (∀ i j, j < i → U i j = 0) ∧
      (∀ i j, (L - 1) i j ≠ 0 ∨ U i j ≠ 0 → A.submatrix σ τ i j ≠ 0) := by
  have hA' : ∀ i j, A i j ≠ 0 → (i, j) ∈ Z := fun i j => (hA i j).1
  have hlt : ∀ {s t : ℕ}, t < n → s < t → (piv t).1 ≠ (piv s).1 ∧ (piv t).2 ≠ (piv s).2 :=
    fun ht hs => (mem_elimPat.1 (hv _ ht).2.1).2 _ hs
  have hi1 : Function.Injective fun k : Fin n => (piv k).1 := by
    intro s t h
    rcases lt_trichotomy (s : ℕ) t with h1 | h1 | h1
    · exact absurd h.symm (hlt t.2 h1).1
    · exact Fin.ext h1
    · exact absurd h (hlt s.2 h1).1
  have hi2 : Function.Injective fun k : Fin n => (piv k).2 := by
    intro s t h
    rcases lt_trichotomy (s : ℕ) t with h1 | h1 | h1
    · exact absurd h.symm (hlt t.2 h1).2
    · exact Fin.ext h1
    · exact absurd h (hlt s.2 h1).2
  let σ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi1)
  let τ := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hi2)
  have hσ : ∀ k, σ k = (piv k).1 := fun _ => rfl
  have hτ : ∀ k, τ k = (piv k).2 := fun _ => rfl
  let L : Matrix (Fin n) (Fin n) F := Matrix.of fun i k =>
    elimMat A piv k (piv i).1 (piv k).2 / elimMat A piv k (piv k).1 (piv k).2
  let U : Matrix (Fin n) (Fin n) F := Matrix.of fun k j => elimMat A piv k (piv k).1 (piv j).2
  have hsub : ∀ k ≤ n, ∀ r c, elimMat A piv k r c ≠ 0 → A r c ≠ 0 := fun k hk r c h =>
    (hA r c).2 (mem_elimPat.1 (elimMat_support hZ hA' (fun t ht => hv t (by omega)) r c h)).1
  refine ⟨σ, τ, L, U, fun k => rfl, ?_, fun i => div_self (hv i i.2).1, fun i j hij => ?_,
    fun i j hij => elimMat_col_zero (hv j j.2).1 hij _, ?_⟩
  · ext i j
    have h0 : elimMat A piv n (piv i).1 (piv j).2 = 0 := elimMat_row_zero (hv i i.2).1 i.2 _
    rw [Matrix.submatrix_apply, hσ, hτ, elimMat_telescope A piv n, h0, add_zero, Matrix.mul_apply,
      Finset.sum_range]
    rfl
  · show elimMat A piv j (piv i).1 (piv j).2 / _ = 0
    rw [elimMat_row_zero (hv i i.2).1 hij, zero_div]
  · rintro i j (h | h)
    · refine hsub j j.2.le (piv i).1 (piv j).2 fun h0 => h ?_
      by_cases hij : i = j
      · subst hij; exact absurd h0 (hv i i.2).1
      · rw [Matrix.sub_apply, Matrix.one_apply_ne hij, sub_zero]
        show elimMat A piv j (piv i).1 (piv j).2 / _ = 0
        rw [h0, zero_div]
    · exact hsub i i.2.le _ _ h

/-- If the earlier pivots are nonzero and the next one vanishes, a leading minor vanishes. -/
lemma leading_minor_eq_zero {k : ℕ} (h : ∀ t < k, elimMat A piv t (piv t).1 (piv t).2 ≠ 0)
    (h0 : elimMat A piv k (piv k).1 (piv k).2 = 0) :
    (Matrix.of fun i j : Fin (k + 1) => A (piv i).1 (piv j).2).det = 0 := by
  let B : Matrix (Fin (k + 1)) (Fin k) F := Matrix.of fun i t =>
    elimMat A piv t (piv i).1 (piv t).2 / elimMat A piv t (piv t).1 (piv t).2
  let C : Matrix (Fin k) (Fin (k + 1)) F := Matrix.of fun t j => elimMat A piv t (piv t).1 (piv j).2
  have hBC : (Matrix.of fun i j : Fin (k + 1) => A (piv i).1 (piv j).2) = B * C := by
    ext i j
    have h1 : elimMat A piv k (piv i).1 (piv j).2 = 0 := by
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 i.2) with hi | hi
      · exact elimMat_row_zero (h i hi) hi _
      · rcases lt_or_eq_of_le (Nat.lt_succ_iff.1 j.2) with hj | hj
        · exact elimMat_col_zero (h j hj) hj _
        · rw [hi, hj]; exact h0
    rw [Matrix.of_apply, elimMat_telescope A piv k, h1, add_zero, Matrix.mul_apply, Finset.sum_range]
    rfl
  by_contra hdet
  have h1 := rank_fin_of_det_ne_zero hdet
  rw [hBC] at h1
  have h2 := (Matrix.rank_mul_le_left B C).trans (Matrix.rank_le_card_width B)
  rw [h1, Fintype.card_fin] at h2
  omega

end Process

/-! ### The outside-in sequence -/

section OutsideIn

variable {n : ℕ} {Z : Set (Fin n × Fin n)}

/-- A down-closed set of `m` elements of `Fin n` is `{0, …, m - 1}`. -/
lemma mem_iff_lt_ncard {D : Set (Fin n)} (hD : ∀ i j, i ≤ j → j ∈ D → i ∈ D) (i : Fin n) :
    i ∈ D ↔ (i : ℕ) < D.ncard := by
  classical
  constructor
  · intro hi
    have h : (Finset.Iic i : Set (Fin n)) ⊆ D := fun j hj => hD j i (by simpa using hj) hi
    have := Set.ncard_le_ncard h (Set.toFinite _)
    rw [Set.ncard_coe_finset, Fin.card_Iic] at this
    omega
  · intro hi
    by_contra h
    have h1 : D ⊆ (Finset.Iio i : Set (Fin n)) := fun j hj => by
      rw [Finset.coe_Iio, Set.mem_Iio]
      by_contra h2
      exact h (hD i j (not_lt.1 h2) hj)
    have := Set.ncard_le_ncard h1 (Set.toFinite _)
    rw [Set.ncard_coe_finset, Fin.card_Iio] at this
    omega

/-- Rows are ordered by `p`, columns by `c`, and `q k` is the position of the pivot column of the
`k`-th row: its last remaining column. -/
def OutsideIn (Z : Set (Fin n × Fin n)) (p c : Equiv.Perm (Fin n)) (q : Fin n → Fin n) : Prop :=
  ∀ k, IsGreatest {m | (p k, c m) ∈ Z ∧ ∀ k' < k, m ≠ q k'} (q k)

/-- The pivot sequence of an ordering (constant after step `n`). -/
def pivots (p c : Equiv.Perm (Fin n)) (q : Fin n → Fin n) (d : Fin n × Fin n) (k : ℕ) :
    Fin n × Fin n :=
  if h : k < n then (p ⟨k, h⟩, c (q ⟨k, h⟩)) else d

lemma pivots_fin (p c : Equiv.Perm (Fin n)) (q : Fin n → Fin n) (d : Fin n × Fin n) (k : Fin n) :
    pivots p c q d k = (p k, c (q k)) := by
  simp [pivots]

/-- Orderings of the rows and columns as required below always exist. -/
lemma exists_orderings (Z : Set (Fin n × Fin n)) : ∃ p c : Equiv.Perm (Fin n),
    (Monotone fun k => rowLen Z (p k)) ∧ Antitone fun m => colLen Z (c m) :=
  ⟨Tuple.sort (rowLen Z), Tuple.sort (OrderDual.toDual ∘ colLen Z), Tuple.monotone_sort (rowLen Z),
    fun _ _ h => Tuple.monotone_sort (OrderDual.toDual ∘ colLen Z) h⟩

section

variable (hZ : Nested Z) (hτ : termRank Z = n) (p c : Equiv.Perm (Fin n))
  (hp : Monotone fun k => rowLen Z (p k)) (hc : Antitone fun m => colLen Z (c m))

include hZ hc in
/-- With columns sorted by decreasing size, each row is an initial segment. -/
lemma mem_iff_lt_rowLen (i m : Fin n) : (i, c m) ∈ Z ↔ (m : ℕ) < rowLen Z i := by
  have hdown : ∀ m m' : Fin n, m ≤ m' → (i, c m') ∈ Z → (i, c m) ∈ Z := by
    intro m m' hm h
    by_contra h0
    -- the column of `m` is strictly inside that of `m'`
    have hss : {r | (r, c m) ∈ Z} ⊂ {r | (r, c m') ∈ Z} := by
      refine ⟨fun r hr => ?_, fun h1 => h0 (h1 h)⟩
      rcases hZ i r with h2 | h2
      · exact h2 _ h
      · exact absurd (h2 _ hr) h0
    exact absurd (hc hm) (not_le.2 (Set.ncard_lt_ncard hss (Set.toFinite _)))
  have h1 := mem_iff_lt_ncard (D := {m | (i, c m) ∈ Z}) hdown m
  have h2 : {m | (i, c m) ∈ Z}.ncard = rowLen Z i := by
    rw [rowLen, ← Set.ncard_image_of_injective _ c.injective]
    congr 1
    ext j
    exact ⟨fun ⟨m, hm, h⟩ => h ▸ hm, fun h => ⟨c.symm j, by simpa using h, by simp⟩⟩
  rw [h2] at h1
  exact h1

include hZ hτ hp in
/-- Term rank `n` forces `λ_(k) ≥ k` (here `k + 1`, counting from zero). -/
lemma succ_le_rowLen (k : Fin n) : (k : ℕ) + 1 ≤ rowLen Z (p k) := by
  classical
  obtain ⟨e, f, he, hf, hef⟩ := exists_matching_fin (Set.toFinite Z)
  have he' : Function.Surjective e :=
    ((Fintype.bijective_iff_injective_and_card e).2 ⟨he, by simp [hτ]⟩).2
  choose g hg using he'
  have h1 : ∀ i, (i, f (g i)) ∈ Z := fun i => by
    have := hef (g i); rwa [hg] at this
  have hinj : Function.Injective fun s : Fin n => f (g (p s)) := by
    intro s t h
    have := congrArg e (hf h)
    rw [hg, hg] at this
    exact p.injective this
  have h2 : ((Finset.Iic k).image fun s => f (g (p s)) : Finset (Fin n)) ⊆
      ({j | (p k, j) ∈ Z} : Set (Fin n)).toFinite.toFinset := by
    intro j hj
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hj
    rw [Set.Finite.mem_toFinset]
    exact hZ.subset_of_rowLen_le (hp (Finset.mem_Iic.1 hs)) (h1 _)
  have h3 := Finset.card_le_card h2
  rw [Finset.card_image_of_injective _ hinj, Fin.card_Iic, ← Set.ncard_eq_toFinset_card] at h3
  exact h3

include hZ hτ hp hc in
/-- The outside-in sequence exists and is unique. -/
theorem existsUnique_outsideIn : ∃! q : Fin n → Fin n, OutsideIn Z p c q := by
  classical
  have hne : ∀ (k : Fin n) (q : Fin n → Fin n),
      ({m | (p k, c m) ∈ Z ∧ ∀ k' < k, m ≠ q k'} : Set (Fin n)).Nonempty := by
    intro k q
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have h1 : ({m | (p k, c m) ∈ Z} : Set (Fin n)) ⊆ ((Finset.Iio k).image q : Finset (Fin n)) := by
      intro m hm
      by_contra h2
      have : m ∈ ({m | (p k, c m) ∈ Z ∧ ∀ k' < k, m ≠ q k'} : Set (Fin n)) :=
        ⟨hm, fun k' hk' h3 => h2 (Finset.mem_coe.2 (Finset.mem_image.2
          ⟨k', Finset.mem_Iio.2 hk', h3.symm⟩))⟩
      rw [h] at this
      exact this
    have h2 := Set.ncard_le_ncard h1 (Set.toFinite _)
    have h3 : ({m | (p k, c m) ∈ Z} : Set (Fin n)).ncard = rowLen Z (p k) := by
      rw [rowLen, ← Set.ncard_image_of_injective _ c.injective]
      congr 1
      ext j
      exact ⟨fun ⟨m, hm, h⟩ => h ▸ hm, fun h => ⟨c.symm j, by simpa using h, by simp⟩⟩
    rw [h3, Set.ncard_coe_finset] at h2
    have h4 := h2.trans Finset.card_image_le
    rw [Fin.card_Iio] at h4
    have := succ_le_rowLen hZ hτ p hp k
    omega
  -- build the sequence one entry at a time
  have hex : ∀ m : ℕ, m ≤ n → ∃ q : Fin n → Fin n, ∀ k : Fin n, (k : ℕ) < m →
      IsGreatest {m | (p k, c m) ∈ Z ∧ ∀ k' < k, m ≠ q k'} (q k) := by
    intro m
    induction m with
    | zero => exact fun _ => ⟨id, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
    | succ m ih =>
      intro hm
      obtain ⟨q, hq⟩ := ih (by omega)
      let k₀ : Fin n := ⟨m, hm⟩
      obtain ⟨x, hx, hxmax⟩ := Set.exists_max_image _ id (Set.toFinite _) (hne k₀ q)
      refine ⟨Function.update q k₀ x, fun k hk => ?_⟩
      have hset : ({m | (p k, c m) ∈ Z ∧ ∀ k' < k, m ≠ Function.update q k₀ x k'} : Set (Fin n)) =
          {m | (p k, c m) ∈ Z ∧ ∀ k' < k, m ≠ q k'} := by
        ext j
        refine and_congr_right fun _ => forall₂_congr fun k' hk' => ?_
        have : k' ≠ k₀ := by
          rintro rfl
          have : m < (k : ℕ) := hk'
          omega
        rw [Function.update_of_ne this]
      rw [hset]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h | h
      · rw [Function.update_of_ne (fun h' => by rw [h'] at h; exact lt_irrefl _ h)]
        exact hq k h
      · have : k = k₀ := Fin.ext h
        subst this
        rw [Function.update_self]
        exact ⟨hx, fun y hy => hxmax y hy⟩
  obtain ⟨q, hq⟩ := hex n le_rfl
  refine ⟨q, fun k => hq k k.2, fun q' hq' => ?_⟩
  have key : ∀ m : ℕ, ∀ k : Fin n, (k : ℕ) = m → q' k = q k := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro k hk
      have hset : ({m | (p k, c m) ∈ Z ∧ ∀ k' < k, m ≠ q' k'} : Set (Fin n)) =
          {m | (p k, c m) ∈ Z ∧ ∀ k' < k, m ≠ q k'} := by
        ext j
        refine and_congr_right fun _ => forall₂_congr fun k' hk' => ?_
        rw [ih k' (by rw [← hk]; exact hk') k' rfl]
      have h1 := hq' k
      rw [hset] at h1
      exact h1.unique (hq k k.2)
  exact funext fun k => key k k rfl

variable {q : Fin n → Fin n} (hq : OutsideIn Z p c q) (d : Fin n × Fin n)

include hq in
lemma outsideIn_injective : Function.Injective q := by
  intro s t h
  rcases lt_trichotomy s t with h1 | h1 | h1
  · exact absurd h.symm ((hq t).1.2 s h1)
  · exact h1
  · exact absurd h ((hq s).1.2 t h1)

lemma mem_elimPat_pivots {k : Fin n} {s m : Fin n} :
    (p s, c m) ∈ elimPat Z (pivots p c q d) k ↔
      (p s, c m) ∈ Z ∧ k ≤ s ∧ ∀ k' < k, m ≠ q k' := by
  rw [mem_elimPat]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, not_lt.1 fun h => ?_, fun k' hk' h => ?_⟩
    · have := (h2 s h).1
      rw [pivots_fin] at this
      exact this rfl
    · have := (h2 k' hk').2
      rw [pivots_fin] at this
      exact this (by rw [h])
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, fun t ht => ?_⟩
    have ht' : t < n := ht.trans k.2
    have := pivots_fin p c q d ⟨t, ht'⟩
    simp only at this
    rw [this]
    refine ⟨fun h => ?_, fun h => h3 ⟨t, ht'⟩ ht (c.injective h)⟩
    have h4 := p.injective h
    subst h4
    exact absurd (show t < t from lt_of_lt_of_le ht h2) (lt_irrefl _)

include hZ hτ hp hc hq in
/-- `prop:elimination`(b): each outside-in pivot lies in the current pattern and satisfies the
zero-fill rule, so it creates no symbolic fill, and the `k`-th pivot (from zero) schedules
`(n - (k + 1)) (λ_(k+1) - (k + 1))` updates. -/
theorem outsideIn_step (k : Fin n) :
    Eligible (elimPat Z (pivots p c q d) k) (p k) (c (q k)) ∧
    NoFill (elimPat Z (pivots p c q d) k) (p k) (c (q k)) ∧
    updates (elimPat Z (pivots p c q d) k) (p k) (c (q k)) =
      (n - ((k : ℕ) + 1)) * (rowLen Z (p k) - ((k : ℕ) + 1)) := by
  classical
  have hmem : ∀ {s m : Fin n}, (p s, c m) ∈ elimPat Z (pivots p c q d) k ↔
      (p s, c m) ∈ Z ∧ k ≤ s ∧ ∀ k' < k, m ≠ q k' := mem_elimPat_pivots p c d
  have hpiv : (p k, c (q k)) ∈ elimPat Z (pivots p c q d) k :=
    hmem.2 ⟨(hq k).1.1, le_rfl, (hq k).1.2⟩
  have hup : ∀ {s m}, k ≤ s → (p k, c m) ∈ Z → (p s, c m) ∈ Z := fun hs h =>
    hZ.subset_of_rowLen_le (hp hs) h
  have hno : NoFill (elimPat Z (pivots p c q d) k) (p k) (c (q k)) := by
    intro r j _ _ hr hj
    obtain ⟨s, rfl⟩ := p.surjective r
    obtain ⟨m, rfl⟩ := c.surjective j
    rw [hmem] at hr hj ⊢
    exact ⟨hup hr.2.1 hj.1, hr.2.1, hj.2.2⟩
  refine ⟨⟨hpiv, (noFill_iff (nested_elimPat hZ _ _) hpiv).1 hno⟩, hno, ?_⟩
  have h1 : {r | r ≠ p k ∧ (r, c (q k)) ∈ elimPat Z (pivots p c q d) k} =
      ((Finset.Ioi k).image p : Finset (Fin n)) := by
    ext r
    obtain ⟨s, rfl⟩ := p.surjective r
    rw [Set.mem_ofPred_eq, hmem, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨h1, -, h2, -⟩
      exact ⟨s, Finset.mem_Ioi.2 (lt_of_le_of_ne h2 fun h => h1 (by rw [h])), rfl⟩
    · rintro ⟨t, ht, h⟩
      obtain rfl := p.injective h
      have ht := Finset.mem_Ioi.1 ht
      exact ⟨fun h => ht.ne' (p.injective h), hup ht.le (hq k).1.1, ht.le, (hq k).1.2⟩
  have hrow : ∀ m, (p k, c m) ∈ Z ↔ (m : ℕ) < rowLen Z (p k) := mem_iff_lt_rowLen hZ c hc (p k)
  have hlen : rowLen Z (p k) ≤ n := by
    have := Set.ncard_le_ncard (Set.subset_univ {j | (p k, j) ∈ Z}) (Set.toFinite _)
    rwa [Set.ncard_univ, Nat.card_fin] at this
  have h2 : {j | j ≠ c (q k) ∧ (p k, j) ∈ elimPat Z (pivots p c q d) k} =
      (((Finset.univ.filter fun m : Fin n => (m : ℕ) < rowLen Z (p k)) \
        (Finset.Iic k).image q).image c : Finset (Fin n)) := by
    ext j
    obtain ⟨m, rfl⟩ := c.surjective j
    rw [Set.mem_ofPred_eq, hmem, Finset.mem_coe, Finset.mem_image]
    constructor
    · rintro ⟨h1, h2, -, h3⟩
      refine ⟨m, Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, (hrow m).1 h2⟩,
        fun h => ?_⟩, rfl⟩
      obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 h
      rcases lt_or_eq_of_le (Finset.mem_Iic.1 ht) with h4 | rfl
      exacts [h3 t h4 rfl, h1 rfl]
    · rintro ⟨m', hm', h⟩
      obtain rfl := c.injective h
      rw [Finset.mem_sdiff, Finset.mem_filter] at hm'
      refine ⟨fun h => hm'.2 (Finset.mem_image.2 ⟨k, Finset.mem_Iic.2 le_rfl,
        (c.injective h).symm⟩), (hrow _).2 hm'.1.2, le_rfl, fun k' hk' h => ?_⟩
      exact hm'.2 (Finset.mem_image.2 ⟨k', Finset.mem_Iic.2 hk'.le, h.symm⟩)
  have h3 : (Finset.Iic k).image q ⊆
      Finset.univ.filter fun m : Fin n => (m : ℕ) < rowLen Z (p k) := by
    intro m hm
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hm
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, (hrow _).1 ?_⟩
    exact hZ.subset_of_rowLen_le (hp (Finset.mem_Iic.1 ht)) (hq t).1.1
  have h4 : (Finset.univ.filter fun m : Fin n => (m : ℕ) < rowLen Z (p k)).card =
      rowLen Z (p k) := by
    have h5 := mem_iff_lt_ncard (n := n) (D := {m | (m : ℕ) < rowLen Z (p k)})
      fun i j hij hj => show (i : ℕ) < _ from lt_of_le_of_lt hij hj
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp only [Finset.mem_univ, true_and]
    rw [rowLen, ← Set.ncard_image_of_injective {m : Fin n | _} c.injective]
    congr 1
    ext j
    obtain ⟨m, rfl⟩ := c.surjective j
    exact ⟨fun ⟨m', hm', h⟩ => by rw [← h]; exact (hrow _).2 hm',
      fun h => ⟨m, (hrow m).1 h, rfl⟩⟩
  rw [updates, h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ p.injective, Finset.card_image_of_injective _ c.injective,
    Finset.card_sdiff_of_subset h3, h4,
    Finset.card_image_of_injective _ (outsideIn_injective p c hq), Fin.card_Iic, Fin.card_Ioi]
  congr 1
  omega

include hZ hτ hp hc hq in
/-- `prop:elimination`(b): the total number of scheduled updates is
`∑_{k=1}^n (n - k) (λ_(k) - k)` (the sum below counts `k` from zero). -/
theorem outsideIn_updates :
    ∑ k : Fin n, updates (elimPat Z (pivots p c q d) k) (p k) (c (q k)) =
      ∑ k : Fin n, (n - ((k : ℕ) + 1)) * (rowLen Z (p k) - ((k : ℕ) + 1)) :=
  Finset.sum_congr rfl fun k _ => (outsideIn_step hZ hτ p c hp hc hq d k).2.2

include hq in
/-- `prop:elimination`(b): generic fillings complete the outside-in sequence without a zero pivot.
The polynomial is nonzero, so over an infinite field its nonvanishing locus is a nonempty open set of
fillings (`exists_filling_eval_ne_zero`). -/
theorem outsideIn_generic (F : Type*) [Field F] :
    ∃ P : MvPolynomial Z F, P ≠ 0 ∧ ∀ A : Matrix (Fin n) (Fin n) F, IsFilling Z A →
      MvPolynomial.eval (fun z : Z => A z.1.1 z.1.2) P ≠ 0 →
      ∀ k : Fin n, elimMat A (pivots p c q d) k (p k) (c (q k)) ≠ 0 := by
  classical
  have hqi := outsideIn_injective p c hq
  let T : ∀ k : Fin n, Matrix (Fin (k + 1)) (Fin (k + 1)) (MvPolynomial Z F) := fun k =>
    Matrix.of fun i j =>
      if h : (pivots p c q d i).1 ∈ Set.univ ∧
        ((pivots p c q d i).1, (pivots p c q d j).2) ∈ Z then
        MvPolynomial.X ⟨((pivots p c q d i).1, (pivots p c q d j).2), h.2⟩ else 0
  have hT : ∀ (k : Fin n) (x : Fin n → Fin n → F), (∀ i j, (i, j) ∉ Z → x i j = 0) →
      MvPolynomial.eval (fun z : Z => x z.1.1 z.1.2) (T k).det =
      (Matrix.of fun i j : Fin (k + 1) => x (pivots p c q d i).1 (pivots p c q d j).2).det := by
    intro k x hx
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [T, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs with h
    · simp
    · rw [map_zero, hx _ _ fun h' => h ⟨trivial, h'⟩]
  have hpv : ∀ (k : Fin n) (i : Fin (k + 1)), ∃ s : Fin n, (s : ℕ) = i ∧
      pivots p c q d i = (p s, c (q s)) := by
    intro k i
    have hi : (i : ℕ) < n := lt_of_lt_of_le i.2 k.2
    exact ⟨⟨i, hi⟩, rfl, pivots_fin p c q d ⟨i, hi⟩⟩
  refine ⟨∏ k, (T k).det, Finset.prod_ne_zero_iff.2 fun k _ h0 => ?_, fun A hA hne k => ?_⟩
  · -- the indicator of the pivot positions gives the identity matrix
    have h1 := hT k (fun i j => if j = c (q (p.symm i)) then 1 else 0) fun i j hij => by
      rw [if_neg]
      rintro rfl
      have := (hq (p.symm i)).1.1
      rw [Equiv.apply_symm_apply] at this
      exact hij this
    rw [h0, map_zero] at h1
    refine one_ne_zero (α := F) ?_
    rw [h1]
    symm
    refine Eq.trans ?_ (Matrix.det_one (n := Fin (k + 1)))
    congr 1
    ext i j
    obtain ⟨s, hs, hs'⟩ := hpv k i
    obtain ⟨t, ht, ht'⟩ := hpv k j
    rw [Matrix.of_apply, hs', ht', Matrix.one_apply]
    simp only [Equiv.symm_apply_apply]
    refine if_congr ⟨fun h => ?_, fun h => ?_⟩ rfl rfl
    · have := hqi (c.injective h)
      exact Fin.ext (by rw [← hs, ← ht, this])
    · have := congrArg Fin.val h
      have h2 : t = s := Fin.ext (by omega)
      rw [h2]
  · rw [map_prod, Finset.prod_ne_zero_iff] at hne
    have key : ∀ m : ℕ, ∀ k : Fin n, (k : ℕ) = m →
        elimMat A (pivots p c q d) k (p k) (c (q k)) ≠ 0 := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro k hk h0
        refine hne k (Finset.mem_univ k) ?_
        rw [hT k A fun i j hij => not_not.1 fun h => hij ((hA i j).1 h)]
        refine leading_minor_eq_zero (k := k) (fun t ht => ?_) (by rw [pivots_fin]; exact h0)
        have ht' : t < n := ht.trans k.2
        have := ih t (by omega) ⟨t, ht'⟩ rfl
        have h3 := pivots_fin p c q d ⟨t, ht'⟩
        simp only at h3 this
        rw [h3]; exact this
    exact key k k rfl

end

end OutsideIn

end LatticeDisk
