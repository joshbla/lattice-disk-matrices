import LatticeDisk.Basic

/-!
# The corner-count lemma (`lem:triangular`)
-/

open Matrix

namespace LatticeDisk

variable {ρ a b : ℝ}

lemma folded_nonneg {x : ℝ} (hx : x ∈ folded a) : 0 ≤ x := by
  obtain ⟨i, rfl⟩ := hx
  exact abs_nonneg _

lemma mem_support_iff {i j : ℤ} :
    (i, j) ∈ support ρ a b ↔ |(i : ℝ) - a| ^ 2 + |(j : ℝ) - b| ^ 2 ≤ ρ ^ 2 := by
  simp [support, sq_abs]

lemma finite_folded_sq_le (a c : ℝ) : {x | x ∈ folded a ∧ x ^ 2 ≤ c}.Finite := by
  have hI : (Set.Icc ⌈a - Real.sqrt c⌉ ⌊a + Real.sqrt c⌋).Finite := Set.finite_Icc _ _
  refine (hI.image fun i : ℤ => |(i : ℝ) - a|).subset ?_
  rintro x ⟨⟨i, rfl⟩, hx⟩
  have h := Real.abs_le_sqrt hx
  rw [abs_abs, abs_le] at h
  exact ⟨i, ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, rfl⟩

lemma finite_quarterDisk (ρ a b : ℝ) : (quarterDisk ρ a b).Finite := by
  refine ((finite_folded_sq_le a (ρ ^ 2)).prod (finite_folded_sq_le b (ρ ^ 2))).subset ?_
  rintro ⟨x, y⟩ ⟨hx, hy, h⟩
  simp only at hx hy h
  exact ⟨⟨hx, by simp only; nlinarith [sq_nonneg y]⟩, ⟨hy, by simp only; nlinarith [sq_nonneg x]⟩⟩

lemma finite_corners (ρ a b : ℝ) : (corners ρ a b).Finite :=
  (finite_quarterDisk ρ a b).subset fun _ hp => hp.prop

lemma corner_ext_of_snd {p q : ℝ × ℝ} (hp : p ∈ corners ρ a b) (hq : q ∈ corners ρ a b)
    (h : p.2 = q.2) : p = q := by
  rcases le_total p.1 q.1 with h1 | h1
  · exact hp.eq_of_le hq.prop ⟨h1, h.le⟩
  · exact (hq.eq_of_le hp.prop ⟨h1, h.ge⟩).symm

lemma corner_fst_le_of_snd_le {p q : ℝ × ℝ} (hp : p ∈ corners ρ a b) (hq : q ∈ corners ρ a b)
    (h : p.2 ≤ q.2) : q.1 ≤ p.1 := by
  by_contra! h1
  exact h1.ne (congrArg Prod.fst (hp.eq_of_le hq.prop ⟨h1.le, h⟩))

/-- Every occupied row has the same support as the row of a corner. -/
lemma exists_corner_of_mem {i j : ℤ} (h : (i, j) ∈ support ρ a b) :
    ∃ p ∈ corners ρ a b, ∀ y ∈ folded b,
      (|(i : ℝ) - a| ^ 2 + y ^ 2 ≤ ρ ^ 2 ↔ y ≤ p.2) := by
  set x := |(i : ℝ) - a| with hx
  have hxa : x ∈ folded a := ⟨i, rfl⟩
  have hfin : {y | y ∈ folded b ∧ x ^ 2 + y ^ 2 ≤ ρ ^ 2}.Finite :=
    (finite_folded_sq_le b (ρ ^ 2)).subset fun y hy => ⟨hy.1, by nlinarith [hy.2, sq_nonneg x]⟩
  obtain ⟨y, ⟨hyb, hy⟩, hymax⟩ := hfin.exists_maximalFor id _
    ⟨|(j : ℝ) - b|, ⟨j, rfl⟩, mem_support_iff.1 h⟩
  have hymax' : ∀ z ∈ folded b, x ^ 2 + z ^ 2 ≤ ρ ^ 2 → z ≤ y := fun z hz hz2 =>
    (le_total z y).elim id fun h' => hymax ⟨hz, hz2⟩ h'
  obtain ⟨p, hle, hp⟩ := (finite_quarterDisk ρ a b).exists_le_maximal
    (show (x, y) ∈ quarterDisk ρ a b from ⟨hxa, hyb, hy⟩)
  have hx0 : 0 ≤ x := folded_nonneg hxa
  have hp2 : p.2 = y := by
    refine le_antisymm (hymax' _ hp.prop.2.1 ?_) hle.2
    have := hp.prop.2.2
    have h1 : x ≤ p.1 := hle.1
    nlinarith
  refine ⟨p, hp, fun z hz => ⟨fun h => hp2 ▸ hymax' z hz h, fun h => ?_⟩⟩
  have hz0 := folded_nonneg hz
  rw [hp2] at h
  nlinarith

/-- The triangular minor: rows `e` and columns `f`, one of each per corner. -/
lemma exists_triangular (ρ a b : ℝ) :
    ∃ e f : Fin (corners ρ a b).ncard → ℤ, Function.Injective e ∧ Function.Injective f ∧
      ∀ p q, (e p, f q) ∈ support ρ a b ↔ q ≤ p := by
  classical
  set C := (finite_corners ρ a b).toFinset with hC
  have hcard : (C.image Prod.snd).card = (corners ρ a b).ncard := by
    rw [Finset.card_image_of_injOn, Set.ncard_eq_toFinset_card _ (finite_corners ρ a b)]
    intro p hp q hq h
    exact corner_ext_of_snd (by simpa [hC] using hp) (by simpa [hC] using hq) h
  let y := (C.image Prod.snd).orderEmbOfFin hcard
  have hy : ∀ p, ∃ c ∈ corners ρ a b, c.2 = y p := fun p => by
    obtain ⟨c, hc, h⟩ := Finset.mem_image.1 ((C.image Prod.snd).orderEmbOfFin_mem hcard p)
    exact ⟨c, (finite_corners ρ a b).mem_toFinset.1 hc, h⟩
  choose c hc hcy using hy
  choose e he using fun p => (hc p).prop.1
  choose f hf using fun p => (hc p).prop.2.1
  have key : ∀ p q, (e p, f q) ∈ support ρ a b ↔ q ≤ p := by
    intro p q
    have he' : |(e p : ℝ) - a| = (c p).1 := he p
    have hf' : |(f q : ℝ) - b| = (c q).2 := hf q
    rw [mem_support_iff, he', hf']
    constructor
    · intro h
      by_contra! hlt
      have h2 : (c p).2 < (c q).2 := by rw [hcy, hcy]; exact y.strictMono hlt
      have := (hc p).eq_of_le
        (show ((c p).1, (c q).2) ∈ quarterDisk ρ a b from ⟨(hc p).prop.1, (hc q).prop.2.1, h⟩)
        ⟨le_rfl, h2.le⟩
      exact h2.ne (by simpa using congrArg Prod.snd this)
    · intro hle
      have h2 : (c q).2 ≤ (c p).2 := by rw [hcy, hcy]; exact y.monotone hle
      have h0 := folded_nonneg (hc q).prop.2.1
      have := (hc p).prop.2.2
      nlinarith
  refine ⟨e, f, fun p q h => ?_, fun p q h => ?_, key⟩
  · exact le_antisymm ((key q p).1 (h ▸ (key p p).2 le_rfl))
      ((key p q).1 (h ▸ (key q q).2 le_rfl))
  · exact le_antisymm ((key q p).1 (h ▸ (key q q).2 le_rfl))
      ((key p q).1 (h ▸ (key p p).2 le_rfl))

/-- The set of nonempty rows. -/
def nonemptyRows (F : Type*) [Zero F] [One F] (ρ a b : ℝ) : Set (ℤ → F) :=
  {v | v ∈ Set.range (disk F ρ a b).row ∧ v ≠ 0}

section Field

variable (F : Type*) [Field F]

lemma disk_apply_ne_zero {i j : ℤ} : disk F ρ a b i j ≠ 0 ↔ (i, j) ∈ support ρ a b := by
  simp [disk]

lemma disk_transpose (ρ a b : ℝ) : (disk F ρ a b)ᵀ = disk F ρ b a := by
  ext i j
  have h : (j, i) ∈ support ρ a b ↔ (i, j) ∈ support ρ b a := by simp [support, add_comm]
  simp only [Matrix.transpose_apply, disk]
  split_ifs <;> tauto

lemma nonemptyRows_eq_range {e f : Fin (corners ρ a b).ncard → ℤ}
    (hef : ∀ p q, (e p, f q) ∈ support ρ a b ↔ q ≤ p) :
    nonemptyRows F ρ a b = Set.range fun p => (disk F ρ a b).row (e p) := by
  classical
  have hinj : Function.Injective fun p => (disk F ρ a b).row (e p) := by
    intro p q h
    have h1 : ∀ k, (e p, f k) ∈ support ρ a b ↔ (e q, f k) ∈ support ρ a b := fun k => by
      rw [← disk_apply_ne_zero F, ← disk_apply_ne_zero F]
      exact not_congr (by rw [show disk F ρ a b (e p) (f k) = disk F ρ a b (e q) (f k) from
        congrFun h (f k)])
    exact le_antisymm ((hef q p).1 ((h1 p).1 ((hef p p).2 le_rfl)))
      ((hef p q).1 ((h1 q).2 ((hef q q).2 le_rfl)))
  have hsub : (Set.range fun p => (disk F ρ a b).row (e p)) ⊆ nonemptyRows F ρ a b := by
    rintro _ ⟨p, rfl⟩
    refine ⟨⟨e p, rfl⟩, fun h => ?_⟩
    exact (disk_apply_ne_zero F).2 ((hef p p).2 le_rfl) (congrFun h (f p))
  have hrow : ∀ v ∈ nonemptyRows F ρ a b, ∃ p ∈ corners ρ a b,
      ∀ j, v j = if |(j : ℝ) - b| ≤ p.2 then 1 else 0 := by
    rintro _ ⟨⟨i, rfl⟩, hv⟩
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hv
    obtain ⟨p, hp, h⟩ := exists_corner_of_mem ((disk_apply_ne_zero F).1 hj)
    refine ⟨p, hp, fun j => ?_⟩
    have := h _ ⟨j, rfl⟩
    simp only [Matrix.row, disk, mem_support_iff, this]
  choose! g hg hgv using hrow
  have hginj : Set.InjOn g (nonemptyRows F ρ a b) := by
    intro v hv w hw h
    ext j
    rw [hgv v hv, hgv w hw, h]
  have hfin : (nonemptyRows F ρ a b).Finite :=
    Set.Finite.of_finite_image ((finite_corners ρ a b).subset (Set.image_subset_iff.2 hg)) hginj
  refine (Set.eq_of_subset_of_ncard_le hsub ?_ hfin).symm
  calc (nonemptyRows F ρ a b).ncard ≤ (corners ρ a b).ncard :=
        Set.ncard_le_ncard_of_injOn g hg hginj (finite_corners ρ a b)
    _ = _ := by rw [← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ,
        Nat.card_fin]

/-- `lem:triangular`, second equality: distinct nonempty rows correspond to corners. -/
theorem ncard_nonemptyRows (ρ a b : ℝ) :
    (nonemptyRows F ρ a b).ncard = (corners ρ a b).ncard := by
  obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ a b
  rw [nonemptyRows_eq_range F hef, ← Set.image_univ, Set.ncard_image_of_injective,
    Set.ncard_univ, Nat.card_fin]
  intro p q h
  have h1 : ∀ k, (e p, f k) ∈ support ρ a b ↔ (e q, f k) ∈ support ρ a b := fun k => by
    rw [← disk_apply_ne_zero F, ← disk_apply_ne_zero F]
    exact not_congr (by rw [show disk F ρ a b (e p) (f k) = disk F ρ a b (e q) (f k) from
      congrFun h (f k)])
  exact le_antisymm ((hef q p).1 ((h1 p).1 ((hef p p).2 le_rfl)))
    ((hef p q).1 ((h1 q).2 ((hef q q).2 le_rfl)))

lemma ncard_corners_swap (ρ a b : ℝ) : (corners ρ b a).ncard = (corners ρ a b).ncard := by
  have h : ∀ a b, Prod.swap '' corners ρ a b ⊆ corners ρ b a := by
    rintro a b _ ⟨p, hp, rfl⟩
    refine ⟨⟨hp.prop.2.1, hp.prop.1, by simpa [add_comm] using hp.prop.2.2⟩, fun q hq hle => ?_⟩
    have := hp.le_of_ge (y := q.swap)
      ⟨hq.2.1, hq.1, by simpa [add_comm] using hq.2.2⟩ ⟨hle.2, hle.1⟩
    exact ⟨this.2, this.1⟩
  have h' : ∀ a b, (corners ρ a b).ncard ≤ (corners ρ b a).ncard := fun a b => by
    rw [← Set.ncard_image_of_injective _ Prod.swap_injective]
    exact Set.ncard_le_ncard (h a b) (finite_corners ρ b a)
  exact le_antisymm (h' b a) (h' a b)

/-- `lem:triangular`, first equality: the rank over any field is the number of corners. -/
theorem eRank_disk (ρ a b : ℝ) : (disk F ρ a b).eRank = (corners ρ a b).ncard := by
  classical
  have hcols : (disk F ρ a b).col = (disk F ρ b a).row := by
    rw [← disk_transpose F ρ a b]; rfl
  have hrank : (disk F ρ a b).cRank = ((corners ρ a b).ncard : Cardinal) := by
    apply le_antisymm
    · have hfin : (nonemptyRows F ρ b a).Finite := by
        obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ b a
        exact nonemptyRows_eq_range F hef ▸ Set.finite_range _
      have hspan : Submodule.span F (Set.range (disk F ρ a b).col)
          ≤ Submodule.span F (nonemptyRows F ρ b a) := by
        rw [Submodule.span_le, hcols]
        intro v hv
        by_cases h0 : v = 0
        · simp [h0]
        · exact Submodule.subset_span ⟨hv, h0⟩
      rw [cRank]
      refine (Submodule.rank_mono hspan).trans ((rank_span_le _).trans ?_)
      rw [← Set.cast_ncard hfin, ncard_nonemptyRows, ncard_corners_swap]
    · obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ a b
      let T : Matrix (Fin (corners ρ a b).ncard) (Fin (corners ρ a b).ncard) F := (disk F ρ a b).submatrix e f
      have hT : T.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular T]
        · exact Finset.prod_eq_one fun p _ => by simp [T, disk, (hef p p).2 le_rfl]
        · intro p q hpq
          have : ¬ q ≤ p := not_le.2 hpq
          simp [T, disk, hef, this]
      have hli : LinearIndependent F T.col :=
        Matrix.linearIndependent_cols_of_det_ne_zero (by rw [hT]; exact one_ne_zero)
      have hli2 : LinearIndependent F fun q => (disk F ρ a b).col (f q) :=
        LinearIndependent.of_comp (LinearMap.funLeft F F e) hli
      have h3 : LinearIndependent F (fun q : Fin (corners ρ a b).ncard =>
          (⟨(disk F ρ a b).col (f q), Submodule.subset_span ⟨f q, rfl⟩⟩ :
            Submodule.span F (Set.range (disk F ρ a b).col))) :=
        LinearIndependent.of_comp (Submodule.subtype _) hli2
      simpa [cRank] using h3.cardinal_lift_le_rank
  rw [eRank, hrank]
  simp

/-- `lem:triangular`, last sentence: a unit lower triangular minor of full rank. -/
theorem exists_unitriangular_minor (ρ a b : ℝ) :
    ∃ e f : Fin (corners ρ a b).ncard → ℤ, Function.Injective e ∧ Function.Injective f ∧
      (∀ p, (disk F ρ a b).submatrix e f p p = 1) ∧
      ∀ p q, p < q → (disk F ρ a b).submatrix e f p q = 0 := by
  obtain ⟨e, f, he, hf, hef⟩ := exists_triangular ρ a b
  refine ⟨e, f, he, hf, fun p => by simp [disk, (hef p p).2 le_rfl], fun p q hpq => ?_⟩
  have : ¬ q ≤ p := not_le.2 hpq
  simp [disk, hef, this]

end Field

end LatticeDisk
