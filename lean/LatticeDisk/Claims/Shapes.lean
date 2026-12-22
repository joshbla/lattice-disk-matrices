import LatticeDisk.Corners
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The corner-count lemma for ellipses and `ℓ_p` disks (`prob:shapes`)

`Corners.lean` with the disk replaced by any bounded set of folded distances that is closed
downwards, followed by the two families the paper names and its ellipse with semi-axes `3` and `8`.
-/

open Matrix

namespace LatticeDisk

/-- The lattice points whose folded distances `(|i - a|, |j - b|)` from `(a, b)` lie in `K`. -/
def shapeSupport (K : Set (ℝ × ℝ)) (a b : ℝ) : Set (ℤ × ℤ) :=
  {p | (|(p.1 : ℝ) - a|, |(p.2 : ℝ) - b|) ∈ K}

open Classical in
/-- The indicator matrix of `shapeSupport K a b`. -/
noncomputable def shapeMatrix (F : Type*) [Zero F] [One F] (K : Set (ℝ × ℝ)) (a b : ℝ) :
    Matrix ℤ ℤ F :=
  fun i j => if (i, j) ∈ shapeSupport K a b then 1 else 0

/-- The folded points in `K`. -/
def shapeQuarter (K : Set (ℝ × ℝ)) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ folded a ∧ p.2 ∈ folded b ∧ p ∈ K}

/-- The maximal folded points. -/
def shapeCorners (K : Set (ℝ × ℝ)) (a b : ℝ) : Set (ℝ × ℝ) :=
  {p | Maximal (· ∈ shapeQuarter K a b) p}

/-- A bounded set that is closed downwards within the closed quarter plane. -/
structure IsQuarterShape (K : Set (ℝ × ℝ)) : Prop where
  down : ∀ {x y x' y' : ℝ}, 0 ≤ x' → x' ≤ x → 0 ≤ y' → y' ≤ y → (x, y) ∈ K → (x', y') ∈ K
  bdd : ∃ M, ∀ p ∈ K, p.1 ≤ M ∧ p.2 ≤ M

lemma IsQuarterShape.swap {K : Set (ℝ × ℝ)} (hK : IsQuarterShape K) :
    IsQuarterShape (Prod.swap ⁻¹' K) where
  down h1 h2 h3 h4 h := hK.down h3 h4 h1 h2 h
  bdd := hK.bdd.imp fun _ hM p hp => (hM _ hp).symm

section Shape

variable {K : Set (ℝ × ℝ)} {a b : ℝ} (hK : IsQuarterShape K)

namespace Shape

lemma mem_shapeSupport_iff {i j : ℤ} :
    (i, j) ∈ shapeSupport K a b ↔ (|(i : ℝ) - a|, |(j : ℝ) - b|) ∈ K := Iff.rfl

lemma finite_folded_le (a c : ℝ) : {x | x ∈ folded a ∧ x ≤ c}.Finite := by
  refine ((Set.finite_Icc ⌈a - c⌉ ⌊a + c⌋).image fun i : ℤ => |(i : ℝ) - a|).subset ?_
  rintro x ⟨⟨i, rfl⟩, hx⟩
  have h := abs_le.1 hx
  exact ⟨i, ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, rfl⟩

include hK in
lemma finite_shapeQuarter (a b : ℝ) : (shapeQuarter K a b).Finite := by
  obtain ⟨M, hM⟩ := hK.bdd
  refine ((finite_folded_le a M).prod (finite_folded_le b M)).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, h⟩
  exact ⟨⟨hx, (hM _ h).1⟩, ⟨hy, (hM _ h).2⟩⟩

include hK in
lemma finite_shapeCorners (a b : ℝ) : (shapeCorners K a b).Finite :=
  (finite_shapeQuarter hK a b).subset fun _ hp => hp.prop

lemma corner_ext_of_snd {p q : ℝ × ℝ} (hp : p ∈ shapeCorners K a b) (hq : q ∈ shapeCorners K a b)
    (h : p.2 = q.2) : p = q := by
  rcases le_total p.1 q.1 with h1 | h1
  · exact hp.eq_of_le hq.prop ⟨h1, h.le⟩
  · exact (hq.eq_of_le hp.prop ⟨h1, h.ge⟩).symm

lemma corner_fst_le_of_snd_le {p q : ℝ × ℝ} (hp : p ∈ shapeCorners K a b) (hq : q ∈ shapeCorners K a b)
    (h : p.2 ≤ q.2) : q.1 ≤ p.1 := by
  by_contra! h1
  exact h1.ne (congrArg Prod.fst (hp.eq_of_le hq.prop ⟨h1.le, h⟩))

include hK in
/-- Every occupied row has the same support as the row of a corner. -/
lemma exists_corner_of_mem {i j : ℤ} (h : (i, j) ∈ shapeSupport K a b) :
    ∃ p ∈ shapeCorners K a b, ∀ y ∈ folded b,
      ((|(i : ℝ) - a|, y) ∈ K ↔ y ≤ p.2) := by
  set x := |(i : ℝ) - a| with hx
  have hxa : x ∈ folded a := ⟨i, rfl⟩
  obtain ⟨M, hM⟩ := hK.bdd
  have hfin : {y | y ∈ folded b ∧ (x, y) ∈ K}.Finite :=
    (finite_folded_le b M).subset fun y hy => ⟨hy.1, (hM _ hy.2).2⟩
  obtain ⟨y, ⟨hyb, hy⟩, hymax⟩ := hfin.exists_maximalFor id _
    ⟨|(j : ℝ) - b|, ⟨j, rfl⟩, mem_shapeSupport_iff.1 h⟩
  have hymax' : ∀ z ∈ folded b, (x, z) ∈ K → z ≤ y := fun z hz hz2 =>
    (le_total z y).elim id fun h' => hymax ⟨hz, hz2⟩ h'
  obtain ⟨p, hle, hp⟩ := (finite_shapeQuarter hK a b).exists_le_maximal
    (show (x, y) ∈ shapeQuarter K a b from ⟨hxa, hyb, hy⟩)
  have hx0 : 0 ≤ x := folded_nonneg hxa
  have hp2 : p.2 = y := by
    refine le_antisymm (hymax' _ hp.prop.2.1 ?_) hle.2
    exact hK.down hx0 hle.1 (folded_nonneg hp.prop.2.1) le_rfl hp.prop.2.2
  refine ⟨p, hp, fun z hz => ⟨fun h => hp2 ▸ hymax' z hz h, fun h => ?_⟩⟩
  have hz0 := folded_nonneg hz
  rw [hp2] at h
  exact hK.down hx0 le_rfl hz0 h hy

include hK in
/-- The triangular minor: rows `e` and columns `f`, one of each per corner. -/
lemma exists_triangular (a b : ℝ) :
    ∃ e f : Fin (shapeCorners K a b).ncard → ℤ, Function.Injective e ∧ Function.Injective f ∧
      ∀ p q, (e p, f q) ∈ shapeSupport K a b ↔ q ≤ p := by
  classical
  set C := (finite_shapeCorners hK a b).toFinset with hC
  have hcard : (C.image Prod.snd).card = (shapeCorners K a b).ncard := by
    rw [Finset.card_image_of_injOn, Set.ncard_eq_toFinset_card _ (finite_shapeCorners hK a b)]
    intro p hp q hq h
    exact corner_ext_of_snd (by simpa [hC] using hp) (by simpa [hC] using hq) h
  let y := (C.image Prod.snd).orderEmbOfFin hcard
  have hy : ∀ p, ∃ c ∈ shapeCorners K a b, c.2 = y p := fun p => by
    obtain ⟨c, hc, h⟩ := Finset.mem_image.1 ((C.image Prod.snd).orderEmbOfFin_mem hcard p)
    exact ⟨c, (finite_shapeCorners hK a b).mem_toFinset.1 hc, h⟩
  choose c hc hcy using hy
  choose e he using fun p => (hc p).prop.1
  choose f hf using fun p => (hc p).prop.2.1
  have key : ∀ p q, (e p, f q) ∈ shapeSupport K a b ↔ q ≤ p := by
    intro p q
    have he' : |(e p : ℝ) - a| = (c p).1 := he p
    have hf' : |(f q : ℝ) - b| = (c q).2 := hf q
    rw [mem_shapeSupport_iff, he', hf']
    constructor
    · intro h
      by_contra! hlt
      have h2 : (c p).2 < (c q).2 := by rw [hcy, hcy]; exact y.strictMono hlt
      have := (hc p).eq_of_le
        (show ((c p).1, (c q).2) ∈ shapeQuarter K a b from ⟨(hc p).prop.1, (hc q).prop.2.1, h⟩)
        ⟨le_rfl, h2.le⟩
      exact h2.ne (by simpa using congrArg Prod.snd this)
    · intro hle
      have h2 : (c q).2 ≤ (c p).2 := by rw [hcy, hcy]; exact y.monotone hle
      have h0 := folded_nonneg (hc q).prop.2.1
      exact hK.down (folded_nonneg (hc p).prop.1) le_rfl h0 h2 (hc p).prop.2.2
  refine ⟨e, f, fun p q h => ?_, fun p q h => ?_, key⟩
  · exact le_antisymm ((key q p).1 (h ▸ (key p p).2 le_rfl))
      ((key p q).1 (h ▸ (key q q).2 le_rfl))
  · exact le_antisymm ((key q p).1 (h ▸ (key q q).2 le_rfl))
      ((key p q).1 (h ▸ (key p p).2 le_rfl))

/-- The set of nonempty rows. -/
def shapeRows (F : Type*) [Zero F] [One F] (K : Set (ℝ × ℝ)) (a b : ℝ) : Set (ℤ → F) :=
  {v | v ∈ Set.range (shapeMatrix F K a b).row ∧ v ≠ 0}

section Field

variable (F : Type*) [Field F]

lemma shape_apply_ne_zero {i j : ℤ} : shapeMatrix F K a b i j ≠ 0 ↔ (i, j) ∈ shapeSupport K a b := by
  simp [shapeMatrix]

lemma shape_transpose (K : Set (ℝ × ℝ)) (a b : ℝ) :
    (shapeMatrix F K a b)ᵀ = shapeMatrix F (Prod.swap ⁻¹' K) b a := by
  ext i j
  rfl

include hK in
lemma shapeRows_eq_range {e f : Fin (shapeCorners K a b).ncard → ℤ}
    (hef : ∀ p q, (e p, f q) ∈ shapeSupport K a b ↔ q ≤ p) :
    shapeRows F K a b = Set.range fun p => (shapeMatrix F K a b).row (e p) := by
  classical
  have hinj : Function.Injective fun p => (shapeMatrix F K a b).row (e p) := by
    intro p q h
    have h1 : ∀ k, (e p, f k) ∈ shapeSupport K a b ↔ (e q, f k) ∈ shapeSupport K a b := fun k => by
      rw [← shape_apply_ne_zero F, ← shape_apply_ne_zero F]
      exact not_congr (by rw [show shapeMatrix F K a b (e p) (f k) = shapeMatrix F K a b (e q) (f k) from
        congrFun h (f k)])
    exact le_antisymm ((hef q p).1 ((h1 p).1 ((hef p p).2 le_rfl)))
      ((hef p q).1 ((h1 q).2 ((hef q q).2 le_rfl)))
  have hsub : (Set.range fun p => (shapeMatrix F K a b).row (e p)) ⊆ shapeRows F K a b := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨e p, rfl⟩, fun h => ?_⟩
    exact (shape_apply_ne_zero F).2 ((hef p p).2 le_rfl) (congrFun h (f p))
  have hrow : ∀ v ∈ shapeRows F K a b, ∃ p ∈ shapeCorners K a b,
      ∀ j, v j = if |(j : ℝ) - b| ≤ p.2 then 1 else 0 := by
    rintro _ ⟨⟨i, rfl⟩, hv⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    obtain ⟨p, hp, h⟩ := exists_corner_of_mem hK ((shape_apply_ne_zero F).1 hj)
    refine ⟨p, hp, fun j => ?_⟩
    have := h _ ⟨j, rfl⟩
    simp only [Matrix.row, shapeMatrix, mem_shapeSupport_iff, this]
  choose! g hg hgv using hrow
  have hginj : Set.InjOn g (shapeRows F K a b) := by
    intro v hv w hw h
    ext j
    rw [hgv v hv, hgv w hw, h]
  have hfin : (shapeRows F K a b).Finite :=
    Set.Finite.of_finite_image ((finite_shapeCorners hK a b).subset (Set.image_subset_iff.2 hg)) hginj
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ hfin).symm
  calc (shapeRows F K a b).ncard ≤ (shapeCorners K a b).ncard :=
        Set.ncard_le_ncard_of_injOn g hg hginj (finite_shapeCorners hK a b)
    _ = _ := by rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
        Nat.card_fin]

include hK in
/-- `lem:triangular`, second equality: distinct nonempty rows correspond to corners. -/
theorem ncard_shapeRows (a b : ℝ) :
    (shapeRows F K a b).ncard = (shapeCorners K a b).ncard := by
  obtain ⟨e, f, -, -, hef⟩ := exists_triangular hK a b
  rw [shapeRows_eq_range hK F hef, ← Set.image_univ, Set.ncard_image_of_injective,
    Set.ncard_univ, Nat.card_fin]
  intro p q h
  have h1 : ∀ k, (e p, f k) ∈ shapeSupport K a b ↔ (e q, f k) ∈ shapeSupport K a b := fun k => by
    rw [← shape_apply_ne_zero F, ← shape_apply_ne_zero F]
    exact not_congr (by rw [show shapeMatrix F K a b (e p) (f k) = shapeMatrix F K a b (e q) (f k) from
      congrFun h (f k)])
  exact le_antisymm ((hef q p).1 ((h1 p).1 ((hef p p).2 le_rfl)))
    ((hef p q).1 ((h1 q).2 ((hef q q).2 le_rfl)))

include hK in
lemma ncard_shapeCorners_swap (a b : ℝ) :
    (shapeCorners (Prod.swap ⁻¹' K) b a).ncard = (shapeCorners K a b).ncard := by
  have h : ∀ (L : Set (ℝ × ℝ)) a b, Prod.swap '' shapeCorners L a b ⊆ shapeCorners (Prod.swap ⁻¹' L) b a := by
    rintro L a b _ ⟨p, hp, rfl⟩
    refine ⟨⟨hp.prop.2.1, hp.prop.1, hp.prop.2.2⟩, fun q hq hle => ?_⟩
    have := hp.le_of_ge (y := q.swap) ⟨hq.2.1, hq.1, hq.2.2⟩ ⟨hle.2, hle.1⟩
    exact ⟨this.2, this.1⟩
  have h' : ∀ {L : Set (ℝ × ℝ)}, IsQuarterShape L → ∀ a b,
      (shapeCorners L a b).ncard ≤ (shapeCorners (Prod.swap ⁻¹' L) b a).ncard := fun hL a b => by
    rw [← Set.ncard_image_of_injective _ Prod.swap_injective]
    exact Set.ncard_le_ncard (h _ a b) (finite_shapeCorners hL.swap b a)
  exact le_antisymm (h' hK.swap b a) (h' hK a b)

include hK in
/-- `lem:triangular`, first equality: the rank over any field is the number of corners. -/
theorem eRank_shape (a b : ℝ) : (shapeMatrix F K a b).eRank = (shapeCorners K a b).ncard := by
  classical
  have hcols : (shapeMatrix F K a b).col = (shapeMatrix F (Prod.swap ⁻¹' K) b a).row := by
    rw [← shape_transpose F K a b]; rfl
  have hrank : (shapeMatrix F K a b).cRank = ((shapeCorners K a b).ncard : Cardinal) := by
    apply le_antisymm
    · have hfin : (shapeRows F (Prod.swap ⁻¹' K) b a).Finite := by
        obtain ⟨e, f, -, -, hef⟩ := exists_triangular hK.swap b a
        exact shapeRows_eq_range hK.swap F hef ▸ Set.finite_range _
      have hspan : Submodule.span F (Set.range (shapeMatrix F K a b).col)
          ≤ Submodule.span F (shapeRows F (Prod.swap ⁻¹' K) b a) := by
        rw [Submodule.span_le, hcols]
        intro v hv
        by_cases h0 : v = 0
        · simp [h0]
        · exact Submodule.subset_span ⟨hv, h0⟩
      rw [cRank]
      refine (Submodule.rank_mono hspan).trans ((rank_span_le _).trans ?_)
      rw [← Set.cast_ncard hfin, ncard_shapeRows hK.swap, ncard_shapeCorners_swap hK]
    · obtain ⟨e, f, -, -, hef⟩ := exists_triangular hK a b
      let T : Matrix (Fin (shapeCorners K a b).ncard) (Fin (shapeCorners K a b).ncard) F := (shapeMatrix F K a b).submatrix e f
      have hT : T.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular T]
        · exact Finset.prod_eq_one fun p _ => by simp [T, shapeMatrix, (hef p p).2 le_rfl]
        · intro p q hpq
          have : ¬ q ≤ p := not_le.2 hpq
          simp [T, shapeMatrix, hef, this]
      have hli : LinearIndependent F T.col :=
        Matrix.linearIndependent_cols_of_det_ne_zero (by rw [hT]; exact one_ne_zero)
      have hli2 : LinearIndependent F fun q => (shapeMatrix F K a b).col (f q) :=
        LinearIndependent.of_comp (LinearMap.funLeft F F e) hli
      have h3 : LinearIndependent F (fun q : Fin (shapeCorners K a b).ncard =>
          (⟨(shapeMatrix F K a b).col (f q), Submodule.subset_span ⟨f q, rfl⟩⟩ :
            Submodule.span F (Set.range (shapeMatrix F K a b).col))) :=
        LinearIndependent.of_comp (Submodule.subtype _) hli2
      simpa [cRank] using h3.cardinal_lift_le_rank
  rw [eRank, hrank]
  simp

include hK in
/-- `lem:triangular`, last sentence: a unit lower triangular minor of full rank. -/
theorem exists_unitriangular_minor (a b : ℝ) :
    ∃ e f : Fin (shapeCorners K a b).ncard → ℤ, Function.Injective e ∧ Function.Injective f ∧
      (∀ p, (shapeMatrix F K a b).submatrix e f p p = 1) ∧
      ∀ p q, p < q → (shapeMatrix F K a b).submatrix e f p q = 0 := by
  obtain ⟨e, f, he, hf, hef⟩ := exists_triangular hK a b
  refine ⟨e, f, he, hf, fun p => by simp [shapeMatrix, (hef p p).2 le_rfl], fun p q hpq => ?_⟩
  have : ¬ q ≤ p := not_le.2 hpq
  simp [shapeMatrix, hef, this]

end Field

end Shape

end Shape

/-- The corner-count lemma in the wording of `lem:triangular`, for a bounded downward-closed `K`:
the rank over any field is the number of distinct nonempty rows and the number of maximal folded
points, and there is a unit lower triangular minor of that size. -/
theorem corner_count_shape (F : Type*) [Field F] {K : Set (ℝ × ℝ)} (hK : IsQuarterShape K)
    (a b : ℝ) :
    (shapeMatrix F K a b).eRank = (shapeCorners K a b).ncard ∧
    (Shape.shapeRows F K a b).ncard = (shapeCorners K a b).ncard ∧
    ∃ e f : Fin (shapeCorners K a b).ncard → ℤ, Function.Injective e ∧ Function.Injective f ∧
      (∀ p, (shapeMatrix F K a b).submatrix e f p p = 1) ∧
      ∀ p q, p < q → (shapeMatrix F K a b).submatrix e f p q = 0 :=
  ⟨Shape.eRank_shape hK F a b, Shape.ncard_shapeRows hK F a b,
    Shape.exists_unitriangular_minor hK F a b⟩

/-! ### Ellipses and `ℓ_p` disks -/

/-- The quarter of the axis-parallel ellipse with semi-axes `A` and `B`. -/
def ellipse (A B : ℝ) : Set (ℝ × ℝ) := {p | (p.1 / A) ^ 2 + (p.2 / B) ^ 2 ≤ 1}

/-- The quarter of the `ℓ_p` disk of radius `ρ`. -/
def lpDisk (p ρ : ℝ) : Set (ℝ × ℝ) := {z | z.1 ^ p + z.2 ^ p ≤ ρ ^ p ∧ 0 ≤ z.1 ∧ 0 ≤ z.2}

lemma mem_shapeSupport_ellipse {A B a b : ℝ} {i j : ℤ} :
    (i, j) ∈ shapeSupport (ellipse A B) a b ↔ (((i : ℝ) - a) / A) ^ 2 + (((j : ℝ) - b) / B) ^ 2 ≤ 1 := by
  simp only [shapeSupport, ellipse, Set.mem_ofPred_eq, div_pow, sq_abs]

lemma mem_shapeSupport_lpDisk {p ρ a b : ℝ} {i j : ℤ} :
    (i, j) ∈ shapeSupport (lpDisk p ρ) a b ↔ |(i : ℝ) - a| ^ p + |(j : ℝ) - b| ^ p ≤ ρ ^ p := by
  simp [shapeSupport, lpDisk]

/-- `lem:triangular` extends to axis-parallel ellipses. -/
theorem isQuarterShape_ellipse {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    IsQuarterShape (ellipse A B) where
  down := by
    intro x y x' y' h1 h2 h3 h4 h
    have h : (x / A) ^ 2 + (y / B) ^ 2 ≤ 1 := h
    show (x' / A) ^ 2 + (y' / B) ^ 2 ≤ 1
    have h5 : (x' / A) ^ 2 ≤ (x / A) ^ 2 := by gcongr
    have h6 : (y' / B) ^ 2 ≤ (y / B) ^ 2 := by gcongr
    linarith
  bdd := by
    refine ⟨max A B, fun z hz => ?_⟩
    have hz : (z.1 / A) ^ 2 + (z.2 / B) ^ 2 ≤ 1 := hz
    constructor
    · have h : z.1 / A ≤ 1 := by nlinarith [sq_nonneg (z.2 / B)]
      exact ((div_le_one hA).1 h).trans (le_max_left _ _)
    · have h : z.2 / B ≤ 1 := by nlinarith [sq_nonneg (z.1 / A)]
      exact ((div_le_one hB).1 h).trans (le_max_right _ _)

/-- `lem:triangular` extends to `ℓ_p` disks for every `p > 0`. -/
theorem isQuarterShape_lpDisk {p ρ : ℝ} (hp : 0 < p) (hρ : 0 ≤ ρ) :
    IsQuarterShape (lpDisk p ρ) where
  down := by
    rintro x y x' y' h1 h2 h3 h4 ⟨h, -, -⟩
    refine ⟨le_trans (add_le_add ?_ ?_) h, h1, h3⟩
    · exact Real.rpow_le_rpow h1 h2 hp.le
    · exact Real.rpow_le_rpow h3 h4 hp.le
  bdd := by
    refine ⟨ρ, ?_⟩
    rintro ⟨x, y⟩ ⟨h, h1, h2⟩
    simp only at h h1 h2 ⊢
    have h3 := Real.rpow_nonneg h1 p
    have h4 := Real.rpow_nonneg h2 p
    exact ⟨(Real.rpow_le_rpow_iff h1 hρ hp).1 (by linarith),
      (Real.rpow_le_rpow_iff h2 hρ hp).1 (by linarith)⟩

/-! ### The ellipse with semi-axes `3` and `8` -/

/-- Counting distinct rows of a pattern given by a decidable test on a finite box. -/
lemma ncard_shapeRows_eq_card (F : Type*) [Field F] {K : Set (ℝ × ℝ)} {a b : ℝ} (I J : Finset ℤ)
    (test : ℤ → ℤ → Bool) (h : ∀ i j, (i, j) ∈ shapeSupport K a b ↔ test i j = true)
    (hI : ∀ i j, test i j = true → i ∈ I ∧ j ∈ J) :
    (Shape.shapeRows F K a b).ncard =
      ((I.image fun i => J.filter fun j => test i j = true).erase ∅).card := by
  classical
  let row : Finset ℤ → ℤ → F := fun T j => if j ∈ T then 1 else 0
  have hrow : Function.Injective row := by
    intro T U hTU
    ext j
    have := congrFun hTU j
    by_cases h1 : j ∈ T <;> by_cases h2 : j ∈ U <;> simp_all [row]
  have hr : ∀ i, (shapeMatrix F K a b).row i = row (J.filter fun j => test i j = true) := by
    intro i
    ext j
    simp only [Matrix.row, shapeMatrix, h, row, Finset.mem_filter]
    exact if_congr ⟨fun h1 => ⟨(hI i j h1).2, h1⟩, fun h1 => h1.2⟩ rfl rfl
  have h0 : row ∅ = 0 := by ext j; simp [row]
  have : Shape.shapeRows F K a b =
      row '' (((I.image fun i => J.filter fun j => test i j = true).erase ∅ : Finset _) : Set _) := by
    ext v
    simp only [Shape.shapeRows, Set.mem_ofPred_eq, Set.mem_range, Finset.coe_erase, Set.mem_image,
      Set.mem_diff, Finset.mem_coe, Finset.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨i, rfl⟩, hv⟩
      rw [hr i] at hv ⊢
      have hne : (J.filter fun j => test i j = true) ≠ ∅ := fun h1 => hv (by rw [h1, h0])
      obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.2 hne
      exact ⟨_, ⟨⟨i, (hI i j (Finset.mem_filter.1 hj).2).1, rfl⟩, hne⟩, rfl⟩
    · rintro ⟨T, ⟨⟨i, -, rfl⟩, hne⟩, rfl⟩
      exact ⟨⟨i, hr i⟩, fun h1 => hne (hrow (h1.trans h0.symm))⟩
  rw [this, Set.ncard_image_of_injective _ hrow, Set.ncard_coe_finset]

/-- The integer form of the ellipse test at the centre `(p/8, q/8)`. -/
def ellipseTest (p q i j : ℤ) : Bool :=
  decide (64 * (8 * i - p) ^ 2 + 9 * (8 * j - q) ^ 2 ≤ 36864)

lemma eRank_ellipse (F : Type*) [Field F] (p q : ℤ) (hp : 0 ≤ p ∧ p ≤ 4) (hq : 0 ≤ q ∧ q ≤ 4) :
    (shapeMatrix F (ellipse 3 8) (p / 8) (q / 8)).eRank =
      (((Finset.Icc (-4 : ℤ) 4).image fun i =>
        (Finset.Icc (-9 : ℤ) 9).filter fun j => ellipseTest p q i j = true).erase ∅).card := by
  have hK := isQuarterShape_ellipse (A := 3) (B := 8) (by norm_num) (by norm_num)
  rw [Shape.eRank_shape hK, ← Shape.ncard_shapeRows hK F,
    ncard_shapeRows_eq_card F (Finset.Icc (-4 : ℤ) 4) (Finset.Icc (-9 : ℤ) 9) (ellipseTest p q)]
  · intro i j
    rw [mem_shapeSupport_ellipse, ellipseTest, decide_eq_true_iff, ← Int.cast_le (R := ℝ)]
    push_cast
    constructor <;> intro h <;> linarith
  · intro i j h
    rw [ellipseTest, decide_eq_true_iff] at h
    have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := 8 * i - p) (b := 24)
      (by nlinarith [sq_nonneg (8 * j - q)]) (by norm_num))
    have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := 8 * j - q) (b := 64)
      (by nlinarith [sq_nonneg (8 * i - p)]) (by norm_num))
    simp only [Finset.mem_Icc]
    omega

/-- The ellipse with semi-axis `3` along the first coordinate and `8` along the second has rank `5`
at `(1/4, 1/4)` and `6` at `(3/8, 1/8)`, so the quarter shift does not maximise its rank. -/
theorem ellipse_three_eight (F : Type*) [Field F] :
    (shapeMatrix F (ellipse 3 8) (1 / 4) (1 / 4)).eRank = 5 ∧
    (shapeMatrix F (ellipse 3 8) (3 / 8) (1 / 8)).eRank = 6 := by
  constructor
  · have h := eRank_ellipse F 2 2 (by norm_num) (by norm_num)
    rw [show (((2 : ℤ) : ℝ) / 8) = 1 / 4 by norm_num] at h
    rw [h]
    exact congrArg Nat.cast (show _ = 5 by decide +kernel)
  · have h := eRank_ellipse F 3 1 (by norm_num) (by norm_num)
    rw [show (((3 : ℤ) : ℝ) / 8) = 3 / 8 by norm_num, show (((1 : ℤ) : ℝ) / 8) = 1 / 8 by norm_num] at h
    rw [h]
    exact congrArg Nat.cast (show _ = 6 by decide +kernel)

end LatticeDisk
