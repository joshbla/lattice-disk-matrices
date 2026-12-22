import LatticeDisk.Radial.Defs
import LatticeDisk.Ferrers

/-!
# Radial polynomial lattice disk matrices and their reduced matrices

`radial L φ ρ a b` is the matrix `A(φ)` on the whole lattice, over any extension `L` of `ℚ(a, b)`.
Its rank is that of the reduced matrix, a Ferrers-truncated kernel on `shape ρ a b`.
-/

namespace LatticeDisk.Radial

open Ferrers Polynomial

/-- The field `ℚ(a, b) ⊆ ℝ`. -/
noncomputable abbrev centreField (a b : ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {a, b}

/-- `a` and `b` as elements of `ℚ(a, b)`. -/
noncomputable def cx (a b : ℝ) : centreField a b :=
  ⟨a, IntermediateField.subset_adjoin _ _ (by simp)⟩

@[inherit_doc cx]
noncomputable def cy (a b : ℝ) : centreField a b :=
  ⟨b, IntermediateField.subset_adjoin _ _ (by simp)⟩

@[simp] lemma coe_cx (a b : ℝ) : (cx a b : ℝ) = a := rfl
@[simp] lemma coe_cy (a b : ℝ) : (cy a b : ℝ) = b := rfl

section Defs

variable (L : Type*) [Field L]

open Classical in
/-- The radial polynomial lattice disk matrix
`A(φ)_{ij} = φ((i - a)² + (j - b)²) 1{(i - a)² + (j - b)² ≤ ρ²}` over an extension `L` of
`ℚ(a, b)`. -/
noncomputable def radial (φ : L[X]) (ρ a b : ℝ) [Algebra (centreField a b) L] : Matrix ℤ ℤ L :=
  fun i j => if (i, j) ∈ support ρ a b then
    φ.eval (((i : L) - algebraMap (centreField a b) L (cx a b)) ^ 2 +
      ((j : L) - algebraMap (centreField a b) L (cy a b)) ^ 2) else 0

/-- `n` is the generic rank of a degree-`m` radial polynomial filling of `D_ρ(a, b)` over `L`: some
nonzero polynomial `G` in the coefficients `α_0, …, α_m` has a nonempty nonvanishing locus, on which
`A(φ)` has degree exactly `m`, no zero on the disk, and rank `n`. -/
def IsGenericRank (m : ℕ) (ρ a b : ℝ) [Algebra (centreField a b) L] (n : ℕ) : Prop :=
  ∃ G : MvPolynomial (Fin (m + 1)) L, G ≠ 0 ∧ (∃ α, MvPolynomial.eval α G ≠ 0) ∧
    ∀ α : Fin (m + 1) → L, MvPolynomial.eval α G ≠ 0 →
      (radial L (polyOf α) ρ a b).eRank = n ∧ α (Fin.last m) ≠ 0 ∧
      ∀ i j : ℤ, (i, j) ∈ support ρ a b → radial L (polyOf α) ρ a b i j ≠ 0

end Defs

open Classical in
/-- Over `ℝ` the entries are the evident ones. -/
theorem radial_real_apply (φ : ℝ[X]) (ρ a b : ℝ) (i j : ℤ) :
    radial ℝ φ ρ a b i j = if (i, j) ∈ support ρ a b then
      φ.eval (((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2) else 0 := rfl

/-! ### Blowing up a finite matrix by repeated and zero rows and columns -/

theorem eRank_blowup {L : Type*} [Field L] {N M : ℕ} (B : Matrix (Fin N) (Fin M) L)
    (A : Matrix ℤ ℤ L) (p q : ℤ → ℕ) (e f : ℕ → ℤ) (hp : ∀ k, p (e k) = k) (hq : ∀ k, q (f k) = k)
    (hA : ∀ i j (hi : p i < N) (hj : q j < M), A i j = B ⟨p i, hi⟩ ⟨q j, hj⟩)
    (hA0 : ∀ i j, (N ≤ p i ∨ M ≤ q j) → A i j = 0) : A.eRank = B.rank := by
  let T : (Fin N → L) →ₗ[L] (ℤ → L) :=
    { toFun := fun v i => if h : p i < N then v ⟨p i, h⟩ else 0
      map_add' := fun v w => by ext i; simp only [Pi.add_apply]; split_ifs <;> simp
      map_smul' := fun c v => by
        ext i; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp }
  have hT : Function.Injective T := by
    intro v w h
    ext k
    have h1 := congrFun h (e k)
    have h2 : p (e k) < N := by rw [hp]; exact k.2
    simp only [T, LinearMap.coe_mk, AddHom.coe_mk, dif_pos h2] at h1
    simpa only [hp] using h1
  have hspan : Submodule.span L (Set.range A.col) =
      (Submodule.span L (Set.range B.col)).map T := by
    rw [Submodule.map_span]
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      by_cases hj : q j < M
      · refine Submodule.subset_span ⟨B.col ⟨q j, hj⟩, ⟨_, rfl⟩, ?_⟩
        ext i
        simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col]
        split_ifs with hi
        · exact (hA i j hi hj).symm
        · exact (hA0 i j (Or.inl (not_lt.1 hi))).symm
      · have : A.col j = 0 := by ext i; exact hA0 i j (Or.inr (not_lt.1 hj))
        rw [this]
        exact Submodule.zero_mem _
    · refine Submodule.span_mono ?_
      rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
      refine ⟨f k, ?_⟩
      have hj : q (f k) < M := by rw [hq]; exact k.2
      ext i
      simp only [T, LinearMap.coe_mk, AddHom.coe_mk, Matrix.col]
      split_ifs with hi
      · have := hA i (f k) hi hj
        simp only [hq] at this
        exact this
      · exact hA0 i (f k) (Or.inl (not_lt.1 hi))
  have h1 : Module.rank L (Submodule.span L (Set.range A.col)) =
      Module.rank L (Submodule.span L (Set.range B.col)) := by
    rw [hspan]
    exact (Submodule.equivMapOfInjective T hT _).rank_eq.symm
  rw [Matrix.eRank, Matrix.cRank, h1, Matrix.rank_eq_finrank_span_cols, ← Module.finrank_eq_rank]
  simp

/-! ### Lattice indices and folded indices -/

/-- A lattice index at the `k`-th folded distance. -/
noncomputable def idx (a : ℝ) (k : ℕ) : ℤ :=
  Classical.epsilon fun i : ℤ => |(i : ℝ) - a| = foldedDist a k

/-- The position of `|i - a|` among the folded distances. -/
noncomputable def pos (a : ℝ) (i : ℤ) : ℕ :=
  Classical.epsilon fun k : ℕ => foldedDist a k = |(i : ℝ) - a|

variable {a b ρ : ℝ}

lemma idx_spec (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : ℕ) :
    |(idx a k : ℝ) - a| = foldedDist a k := by
  have h : foldedDist a k ∈ folded a := range_foldedDist ha ▸ ⟨k, rfl⟩
  exact Classical.epsilon_spec (p := fun i : ℤ => |(i : ℝ) - a| = foldedDist a k) h

lemma pos_spec (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : ℤ) :
    foldedDist a (pos a i) = |(i : ℝ) - a| := by
  have h : |(i : ℝ) - a| ∈ Set.range (foldedDist a) := (range_foldedDist ha).symm ▸ ⟨i, rfl⟩
  exact Classical.epsilon_spec (p := fun k : ℕ => foldedDist a k = |(i : ℝ) - a|) h

lemma pos_idx (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : ℕ) : pos a (idx a k) = k :=
  (foldedDist_strictMono a).injective (by rw [pos_spec ha, idx_spec ha])

lemma mem_support_pos (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    {i j : ℤ} : (i, j) ∈ support ρ a b ↔ (pos a i, pos b j) ∈ shape ρ a b := by
  rw [mem_support_iff, mem_shape, pos_spec ha, pos_spec hb]

lemma mem_support_idx (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    {i j : ℕ} : (idx a i, idx b j) ∈ support ρ a b ↔ (i, j) ∈ shape ρ a b := by
  rw [mem_support_pos ha hb, pos_idx ha, pos_idx hb]

lemma lt_of_mem {i j : ℕ} (h : (i, j) ∈ shape ρ a b) :
    i < numRows ρ a b ∧ j < numCols ρ a b :=
  ⟨YoungDiagram.mem_iff_lt_colLen.1 (YoungDiagram.up_left_mem _ le_rfl (Nat.zero_le _) h),
    YoungDiagram.mem_iff_lt_rowLen.1 (YoungDiagram.up_left_mem _ (Nat.zero_le _) le_rfl h)⟩

/-- `u_k` and `v_k`, the squared folded distances, as elements of `ℚ(a, b)`. -/
noncomputable def rowSq (a b : ℝ) (k : ℕ) : centreField a b := ((idx a k : centreField a b) - cx a b) ^ 2

@[inherit_doc rowSq]
noncomputable def colSq (a b : ℝ) (k : ℕ) : centreField a b := ((idx b k : centreField a b) - cy a b) ^ 2

lemma coe_rowSq (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : ℕ) :
    (rowSq a b k : ℝ) = foldedDist a k ^ 2 := by
  rw [← idx_spec ha, sq_abs]; simp [rowSq]

lemma coe_colSq (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (k : ℕ) :
    (colSq a b k : ℝ) = foldedDist b k ^ 2 := by
  rw [← idx_spec hb, sq_abs]; simp [colSq]

lemma rowSq_pos (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : ℤ) :
    rowSq a b (pos a i) = ((i : centreField a b) - cx a b) ^ 2 := by
  apply Subtype.ext
  rw [coe_rowSq ha, pos_spec ha, sq_abs]; simp

lemma colSq_pos (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (j : ℤ) :
    colSq a b (pos b j) = ((j : centreField a b) - cy a b) ^ 2 := by
  apply Subtype.ext
  rw [coe_colSq hb, pos_spec hb, sq_abs]; simp

section Reduced

variable (L : Type*) [Field L] [Algebra (centreField a b) L]

/-- The reduced matrix `Ã(φ)`. -/
noncomputable def reduced (φ : L[X]) (ρ a b : ℝ) [Algebra (centreField a b) L] :
    Matrix (Fin (numRows ρ a b)) (Fin (numCols ρ a b)) L :=
  kernel (shape ρ a b) φ (fun i => algebraMap (centreField a b) L (rowSq a b i))
    (fun j => algebraMap (centreField a b) L (colSq a b j))

lemma radial_eq (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (φ : L[X])
    (i j : ℤ) [Decidable ((pos a i, pos b j) ∈ shape ρ a b)] :
    radial L φ ρ a b i j = if (pos a i, pos b j) ∈ shape ρ a b then
      φ.eval (algebraMap (centreField a b) L (rowSq a b (pos a i)) +
        algebraMap (centreField a b) L (colSq a b (pos b j))) else 0 := by
  rw [rowSq_pos ha, colSq_pos hb]
  simp only [radial, mem_support_pos ha hb, map_pow, map_sub, map_intCast]

/-- `rank A(φ) = rank Ã(φ)`. -/
theorem eRank_radial (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (φ : L[X]) : (radial L φ ρ a b).eRank = (reduced L φ ρ a b).rank := by
  classical
  refine eRank_blowup _ _ (pos a) (pos b) (idx a) (idx b) (pos_idx ha) (pos_idx hb) ?_ ?_
  · intro i j hi hj
    rw [radial_eq L ha hb]
    simp only [reduced, kernel, Matrix.of_apply]
  · intro i j h
    rw [radial_eq L ha hb, if_neg]
    intro hc
    have := lt_of_mem hc
    omega

/-- `thm:ferrers-duality`(b) for the disk: every polynomial of degree at most `m`. -/
theorem eRank_radial_le (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    {m : ℕ} (φ : L[X]) (hφ : φ.natDegree ≤ m) :
    (radial L φ ρ a b).eRank ≤ kappa (m + 1) (shape ρ a b) := by
  rw [eRank_radial L ha hb]
  have h := rank_le_kappa m (shape ρ a b) φ hφ
    (fun i : Fin (numRows ρ a b) => algebraMap (centreField a b) L (rowSq a b i))
    (fun j : Fin (numCols ρ a b) => algebraMap (centreField a b) L (colSq a b j))
  exact_mod_cast h.1.trans h.2

lemma strictMono_sq (a : ℝ) (N : ℕ) : StrictMono fun i : Fin N => foldedDist a i ^ 2 :=
  fun i _ h => pow_lt_pow_left₀ (foldedDist_strictMono a h) (foldedDist_nonneg a i) two_ne_zero

/-- `thm:ferrers-duality`(c) for the disk: the generic rank is `κ_{m+1}(D̃_ρ(a, b))`. -/
theorem isGenericRank_kappa (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (m : ℕ) (ρ : ℝ) : IsGenericRank L m ρ a b (kappa (m + 1) (shape ρ a b)) := by
  classical
  obtain ⟨G, h1, h2, h3⟩ := generic_rank_of_mem m (hasSize_shape ρ a b)
    (strictMono_sq a _) (strictMono_sq b _) (T := ρ ^ 2) (fun _ _ => mem_shape)
    (K := centreField a b) (uK := fun i => rowSq a b i) (vK := fun j => colSq a b j)
    (fun i => coe_rowSq ha i) (fun j => coe_colSq hb j) L
  refine ⟨G, h1, h2, fun α hα => ?_⟩
  obtain ⟨h4, h5, h6⟩ := h3 α hα
  refine ⟨?_, h5, fun i j hij => ?_⟩
  · rw [eRank_radial L ha hb]
    exact_mod_cast h4
  · have hm := (mem_support_pos ha hb).1 hij
    rw [radial_eq L ha hb, if_pos hm]
    exact h6 ⟨_, (lt_of_mem hm).1⟩ ⟨_, (lt_of_mem hm).2⟩ hm

/-- The generic rank is unique. -/
theorem IsGenericRank.unique {m n n' : ℕ} (h : IsGenericRank L m ρ a b n)
    (h' : IsGenericRank L m ρ a b n') : n = n' := by
  obtain ⟨G, h1, -, h2⟩ := h
  obtain ⟨G', h1', -, h2'⟩ := h'
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap (centreField a b) L).injective
  have : Infinite L := Infinite.of_injective ((↑) : ℕ → L) Nat.cast_injective
  obtain ⟨α, hα⟩ : ∃ α, MvPolynomial.eval α (G * G') ≠ 0 := by
    by_contra! hc
    exact mul_ne_zero h1 h1' (MvPolynomial.funext fun α => by rw [hc α, map_zero])
  rw [map_mul] at hα
  have h3 := (h2 α (left_ne_zero_of_mul hα)).1
  rw [(h2' α (right_ne_zero_of_mul hα)).1] at h3
  exact_mod_cast h3.symm

end Reduced

/-- The indicator rank `r` is the number of distinct row lengths of the reduced shape. -/
theorem eRank_disk_eq_numLengths (K : Type*) [Field K] (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (ρ : ℝ) :
    (disk K ρ a b).eRank = numLengths (shape ρ a b) := by
  classical
  let g : ℕ → ℤ → K := fun l j => if pos b j < l then 1 else 0
  have hg : Function.Injective g := by
    have key : ∀ l l', l < l' → g l ≠ g l' := by
      intro l l' hl h
      have := congrFun h (idx b l)
      simp [g, pos_idx hb, hl] at this
    intro l l' h
    rcases lt_trichotomy l l' with h1 | h1 | h1
    · exact absurd h (key _ _ h1)
    · exact h1
    · exact absurd h.symm (key _ _ h1)
  have hrow : ∀ i, (disk K ρ a b).row i = g ((shape ρ a b).rowLen (pos a i)) := by
    intro i
    ext j
    simp only [Matrix.row, disk, g, mem_support_pos ha hb, YoungDiagram.mem_iff_lt_rowLen]
  have hset : nonemptyRows K ρ a b =
      g '' (((Finset.Icc 1 (numRows ρ a b)).image (lam (shape ρ a b)) : Finset ℕ) : Set ℕ) := by
    ext v
    simp only [nonemptyRows, Set.mem_ofPred_eq, Set.mem_range, Set.mem_image, Finset.coe_image,
      Finset.coe_Icc, Set.mem_Icc]
    constructor
    · rintro ⟨⟨i, rfl⟩, h0⟩
      refine ⟨_, ⟨pos a i + 1, ⟨by omega, ?_⟩, rfl⟩, (hrow i).symm⟩
      by_contra hc
      apply h0
      rw [hrow]
      have h1 : (shape ρ a b).rowLen (pos a i) = 0 := by
        by_contra h2
        have := lt_colLen.2 (Nat.pos_of_ne_zero h2)
        unfold numRows at hc
        omega
      ext j
      simp [g, h1]
    · rintro ⟨_, ⟨k, ⟨hk1, hk2⟩, rfl⟩, rfl⟩
      have h1 : g (lam (shape ρ a b) k) = (disk K ρ a b).row (idx a (k - 1)) := by
        rw [hrow, pos_idx ha]; rfl
      refine ⟨⟨_, h1.symm⟩, fun h => ?_⟩
      have h2 := congrFun h (idx b 0)
      have h3 : 0 < lam (shape ρ a b) k := lt_colLen.1 (show k - 1 < numRows ρ a b by omega)
      simp [g, pos_idx hb, h3] at h2
  rw [eRank_disk, ← ncard_nonemptyRows K, hset, Set.ncard_image_of_injective _ hg,
    Set.ncard_coe_finset]
  rfl

end LatticeDisk.Radial
