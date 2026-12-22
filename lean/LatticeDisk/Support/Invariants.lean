import LatticeDisk.Support.Fillings
import LatticeDisk.Corners

/-!
# Filling invariants of the disk pattern (`prop:filling-invariants`)

Also the max-plus rank and the chord lengths discussed after the proposition.
-/

open Matrix

namespace LatticeDisk

variable {ρ a b : ℝ}

/-- `k` all-ones combinatorial rectangles cover the pattern `S` exactly. The least such `k` is the
Boolean rank. -/
def BooleanCover (S : Set (ℤ × ℤ)) (k : ℕ) : Prop :=
  ∃ I J : Fin k → Set ℤ, S = ⋃ l, I l ×ˢ J l

/-- `D` factors through inner dimension `k` with entrywise nonnegative real factors. The least such
`k` is the nonnegative rank. -/
def NonnegFactor (D : Matrix ℤ ℤ ℝ) (k : ℕ) : Prop :=
  ∃ (U : Matrix ℤ (Fin k) ℝ) (V : Matrix (Fin k) ℤ ℝ), (∀ i l, 0 ≤ U i l) ∧ (∀ l j, 0 ≤ V l j) ∧
    D = U * V

/-- The matrix over `ℝ ∪ {-∞}` with entry `0` on the disk and `-∞` off it. -/
noncomputable def tropicalDisk (ρ a b : ℝ) : Matrix ℤ ℤ (WithBot ℝ) := by
  classical exact fun i j => if (i, j) ∈ support ρ a b then 0 else ⊥

/-- `S` is the entrywise maximum of `k` terms `u_i + v_j` over `ℝ ∪ {-∞}`; the empty maximum is
`-∞`. The least such `k` is the max-plus separable rank. -/
def MaxPlusFactor (S : Matrix ℤ ℤ (WithBot ℝ)) (k : ℕ) : Prop :=
  ∃ u v : Fin k → ℤ → WithBot ℝ, ∀ i j, S i j = Finset.univ.sup fun l => u l i + v l j

/-- The rows of the disk are nested. -/
lemma support_nested (ρ a b : ℝ) (i i' : ℤ) :
    (∀ j, (i, j) ∈ support ρ a b → (i', j) ∈ support ρ a b) ∨
    (∀ j, (i', j) ∈ support ρ a b → (i, j) ∈ support ρ a b) := by
  rcases le_total (((i' : ℝ) - a) ^ 2) (((i : ℝ) - a) ^ 2) with h | h
  · left; intro j hj
    have : ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ ρ ^ 2 := hj
    show ((i' : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ ρ ^ 2
    linarith
  · right; intro j hj
    have : ((i' : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ ρ ^ 2 := hj
    show ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ ρ ^ 2
    linarith

section Triangular

variable {r : ℕ} {e f : Fin r → ℤ}

/-- Every nonempty row equals one of the rows of the triangular minor. -/
lemma exists_row_eq {e f : Fin (corners ρ a b).ncard → ℤ}
    (hef : ∀ p q, (e p, f q) ∈ support ρ a b ↔ q ≤ p) {i j : ℤ} (hij : (i, j) ∈ support ρ a b) :
    ∃ q, ∀ j', (i, j') ∈ support ρ a b ↔ (e q, j') ∈ support ρ a b := by
  have h : (disk ℚ ρ a b).row i ∈ nonemptyRows ℚ ρ a b :=
    ⟨⟨i, rfl⟩, fun h => (disk_apply_ne_zero ℚ).2 hij (congrFun h j)⟩
  rw [nonemptyRows_eq_range ℚ hef] at h
  obtain ⟨q, hq⟩ := h
  refine ⟨q, fun j' => ?_⟩
  rw [← disk_apply_ne_zero ℚ, ← disk_apply_ne_zero ℚ]
  exact not_congr (by rw [show disk ℚ ρ a b (e q) j' = disk ℚ ρ a b i j' from congrFun hq j'])

lemma row_mono (hef : ∀ p q, (e p, f q) ∈ support ρ a b ↔ q ≤ p) {p q : Fin r} (hpq : p ≤ q)
    {j : ℤ} (hj : (e p, j) ∈ support ρ a b) : (e q, j) ∈ support ρ a b := by
  rcases support_nested ρ a b (e p) (e q) with h | h
  · exact h j hj
  · have := (hef p q).1 (h _ ((hef q q).2 le_rfl))
    rwa [le_antisymm this hpq]

lemma isLeast_booleanCover (ρ a b : ℝ) :
    IsLeast {k | BooleanCover (support ρ a b) k} (corners ρ a b).ncard := by
  obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ a b
  constructor
  · refine ⟨fun p => {i | (i, f p) ∈ support ρ a b}, fun p => {j | (e p, j) ∈ support ρ a b}, ?_⟩
    ext ⟨i, j⟩
    simp only [Set.mem_iUnion, Set.mem_prod, Set.mem_ofPred_eq]
    constructor
    · intro hij
      obtain ⟨q, hq⟩ := exists_row_eq hef hij
      exact ⟨q, (hq _).2 ((hef q q).2 le_rfl), (hq _).1 hij⟩
    · rintro ⟨p, h1, h2⟩
      obtain ⟨q, hq⟩ := exists_row_eq hef h1
      exact (hq _).2 (row_mono hef ((hef q p).1 ((hq _).1 h1)) h2)
  · rintro k ⟨I, J, hIJ⟩
    have h1 : ∀ p, ∃ l, (e p, f p) ∈ I l ×ˢ J l := fun p => by
      have := (hef p p).2 le_rfl
      rw [hIJ] at this
      exact Set.mem_iUnion.1 this
    choose l hl using h1
    have hle : ∀ p q, l p = l q → q ≤ p := fun p q h => by
      rw [← hef, hIJ]
      exact Set.mem_iUnion.2 ⟨l p, (hl p).1, h ▸ (hl q).2⟩
    have := Fintype.card_le_of_injective l fun p q h => le_antisymm (hle q p h.symm) (hle p q h)
    simpa using this

lemma isLeast_nonnegFactor (ρ a b : ℝ) :
    IsLeast {k | NonnegFactor (disk ℝ ρ a b) k} (corners ρ a b).ncard := by
  classical
  obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ a b
  constructor
  · refine ⟨Matrix.of fun i p => if ∀ j, (i, j) ∈ support ρ a b ↔ (e p, j) ∈ support ρ a b then 1 else 0,
      Matrix.of fun p j => if (e p, j) ∈ support ρ a b then 1 else 0, fun i l => ?_, fun l j => ?_, ?_⟩
    · rw [Matrix.of_apply]; split_ifs <;> norm_num
    · rw [Matrix.of_apply]; split_ifs <;> norm_num
    · ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.of_apply]
      by_cases hq : ∃ q, ∀ j', (i, j') ∈ support ρ a b ↔ (e q, j') ∈ support ρ a b
      · obtain ⟨q, hq⟩ := hq
        rw [Finset.sum_eq_single q]
        · rw [if_pos hq]
          simp [disk, hq j]
        · intro p _ hpq
          rw [if_neg, zero_mul]
          intro hp
          exact hpq (le_antisymm ((hef q p).1 ((hq _).1 ((hp _).2 ((hef p p).2 le_rfl))))
            ((hef p q).1 ((hp _).1 ((hq _).2 ((hef q q).2 le_rfl)))))
        · simp
      · have h1 : (i, j) ∉ support ρ a b := fun h => hq (exists_row_eq hef h)
        push Not at hq
        rw [Finset.sum_eq_zero]
        · simp [disk, h1]
        · intro p _
          rw [if_neg (by push Not; exact hq p), zero_mul]
  · rintro k ⟨U, V, -, -, hUV⟩
    have hdet : ((disk ℝ ρ a b).submatrix e f).det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular]
      · exact Finset.prod_ne_zero_iff.2 fun p _ => (disk_apply_ne_zero ℝ).2 ((hef p p).2 le_rfl)
      · intro p q hpq
        exact not_not.1 fun h => not_le.2 hpq ((hef p q).1 ((disk_apply_ne_zero ℝ).1 h))
    have h1 := rank_fin_of_det_ne_zero hdet
    have h2 : (disk ℝ ρ a b).submatrix e f = U.submatrix e id * V.submatrix id f := by
      rw [hUV]; ext p q; simp [Matrix.mul_apply]
    rw [h2] at h1
    have h3 := (Matrix.rank_mul_le_left (U.submatrix e id) (V.submatrix id f)).trans
      (Matrix.rank_le_card_width _)
    rw [h1] at h3
    simpa using h3

end Triangular

lemma isFilling_disk (F : Type*) [Field F] (ρ a b : ℝ) :
    IsFilling (support ρ a b) (disk F ρ a b) := fun _ _ => disk_apply_ne_zero F

/-- Every filling has rank at least the indicator rank. -/
lemma corners_le_eRank {F : Type*} [Field F] {A : Matrix ℤ ℤ F}
    (hA : IsFilling (support ρ a b) A) : ((corners ρ a b).ncard : ℕ∞) ≤ A.eRank := by
  obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ a b
  refine le_eRank_of_det_ne_zero (e := e) (f := f) ?_
  rw [Matrix.det_of_isLowerTriangular]
  · exact Finset.prod_ne_zero_iff.2 fun p _ => (hA _ _).2 ((hef p p).2 le_rfl)
  · intro p q hpq
    exact not_not.1 fun h => not_le.2 hpq ((hef p q).1 ((hA _ _).1 h))

/-- `prop:filling-invariants`(a): the indicator rank equals the Boolean rank, the nonnegative real
rank, and the minimum rank of a filling. -/
theorem filling_invariants (F : Type*) [Field F] (ρ a b : ℝ) :
    ∃ r : ℕ, (disk F ρ a b).eRank = r ∧
      IsLeast {k | BooleanCover (support ρ a b) k} r ∧
      IsLeast {k | NonnegFactor (disk ℝ ρ a b) k} r ∧
      IsLeast {k : ℕ | ∃ A : Matrix ℤ ℤ F, IsFilling (support ρ a b) A ∧ A.eRank = k} r := by
  refine ⟨_, eRank_disk F ρ a b, isLeast_booleanCover ρ a b, isLeast_nonnegFactor ρ a b,
    ⟨_, isFilling_disk F ρ a b, eRank_disk F ρ a b⟩, ?_⟩
  rintro k ⟨A, hA, hk⟩
  have := corners_le_eRank hA
  rw [hk] at this
  exact_mod_cast this

/-- `prop:filling-invariants`(b): over a field with at least three elements the ranks of fillings
are exactly the integers from the indicator rank to the term rank. -/
theorem filling_ranks (F : Type*) [Field F] (hF : 3 ≤ ENat.card F) (ρ a b : ℝ) (k : ℕ) :
    (∃ A : Matrix ℤ ℤ F, IsFilling (support ρ a b) A ∧ A.eRank = k) ↔
      (disk F ρ a b).eRank ≤ k ∧ k ≤ termRank (support ρ a b) := by
  have hS := finite_support ρ a b
  constructor
  · rintro ⟨A, hA, hk⟩
    refine ⟨?_, ?_⟩
    · rw [eRank_disk, ← hk]; exact corners_le_eRank hA
    · have := eRank_le_termRank hS fun i j => (hA i j).1
      rw [hk] at this
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_ne_one hF
    obtain ⟨B, hB, -, hr⟩ := exists_filling_eRank_eq_termRank hS one_ne_zero hc0 hc1.symm
    exact exists_filling_eRank_eq hS (isFilling_disk F ρ a b) hB h1
      (by rw [hr]; exact_mod_cast h2)

/-- `prop:filling-invariants`(b): if `char F ≠ 2`, the term rank is attained with entries `±1`. -/
theorem filling_signs (F : Type*) [Field F] (hF : ringChar F ≠ 2) (ρ a b : ℝ) :
    ∃ A : Matrix ℤ ℤ F, IsFilling (support ρ a b) A ∧
      (∀ i j, (i, j) ∈ support ρ a b → A i j = 1 ∨ A i j = -1) ∧
      A.eRank = termRank (support ρ a b) :=
  exists_filling_eRank_eq_termRank (finite_support ρ a b) one_ne_zero
    (neg_ne_zero.2 one_ne_zero) (Ring.neg_one_ne_one_of_char_ne_two hF).symm

/-- `prop:filling-invariants`(b): over an infinite field the fillings of rank `τ` contain a nonempty
Zariski-open set, the locus where a polynomial `P` in the entries does not vanish. -/
theorem filling_generic (F : Type*) [Field F] [Infinite F] (ρ a b : ℝ) :
    ∃ P : MvPolynomial (support ρ a b) F,
      (∃ A : Matrix ℤ ℤ F, IsFilling (support ρ a b) A ∧
        MvPolynomial.eval (fun p : support ρ a b => A p.1.1 p.1.2) P ≠ 0) ∧
      ∀ A : Matrix ℤ ℤ F, IsFilling (support ρ a b) A →
        MvPolynomial.eval (fun p : support ρ a b => A p.1.1 p.1.2) P ≠ 0 →
        A.eRank = termRank (support ρ a b) := by
  obtain ⟨P, hP, h⟩ := generic_eRank_eq_termRank F (finite_support ρ a b)
  exact ⟨P, exists_filling_eval_ne_zero (finite_support ρ a b) hP, h⟩

/-- `prop:filling-invariants`(b): over `GF(2)` the only filling is the indicator, so only its rank
occurs. -/
theorem filling_two {A : Matrix ℤ ℤ (ZMod 2)} (hA : IsFilling (support ρ a b) A) :
    A = disk (ZMod 2) ρ a b ∧ A.eRank = (disk (ZMod 2) ρ a b).eRank := by
  have h : A = disk (ZMod 2) ρ a b := by
    have key : ∀ x : ZMod 2, x ≠ 0 → x = 1 := by decide
    ext i j
    by_cases hij : (i, j) ∈ support ρ a b
    · rw [key _ ((hA i j).2 hij), key _ ((disk_apply_ne_zero (ZMod 2)).2 hij)]
    · rw [not_not.1 fun h => hij ((hA i j).1 h),
        not_not.1 fun h => hij ((disk_apply_ne_zero (ZMod 2)).1 h)]
  exact ⟨h, by rw [h]⟩

/-! ### Max-plus rank and chord lengths -/

lemma maxPlusFactor_iff (ρ a b : ℝ) (k : ℕ) :
    MaxPlusFactor (tropicalDisk ρ a b) k ↔ BooleanCover (support ρ a b) k := by
  classical
  constructor
  · rintro ⟨u, v, h⟩
    refine ⟨fun l => {i | u l i ≠ ⊥}, fun l => {j | v l j ≠ ⊥}, ?_⟩
    ext ⟨i, j⟩
    have h1 : (i, j) ∈ support ρ a b ↔ tropicalDisk ρ a b i j ≠ ⊥ := by
      by_cases hij : (i, j) ∈ support ρ a b <;> simp [tropicalDisk, hij]
    rw [h1, h i j, Ne, Finset.sup_eq_bot_iff]
    simp [WithBot.add_eq_bot, not_or]
  · rintro ⟨I, J, h⟩
    refine ⟨fun l i => if i ∈ I l then 0 else ⊥, fun l j => if j ∈ J l then 0 else ⊥,
      fun i j => ?_⟩
    have h1 : (i, j) ∈ support ρ a b ↔ ∃ l, i ∈ I l ∧ j ∈ J l := by rw [h]; simp
    by_cases hij : (i, j) ∈ support ρ a b
    · obtain ⟨l, h2, h3⟩ := h1.1 hij
      simp only [tropicalDisk, if_pos hij]
      apply le_antisymm
      · refine le_trans (by simp [h2, h3]) (Finset.le_sup (Finset.mem_univ l))
      · refine Finset.sup_le fun m _ => ?_
        by_cases h4 : i ∈ I m <;> by_cases h5 : j ∈ J m <;> simp [h4, h5]
    · simp only [tropicalDisk, if_neg hij]
      refine ((Finset.sup_eq_bot_iff _ _).2 fun l _ => ?_).symm
      by_cases h4 : i ∈ I l <;> by_cases h5 : j ∈ J l <;> simp [h4, h5]
      exact hij (h1.2 ⟨l, h4, h5⟩)

/-- The paragraph after `prop:filling-invariants`: the max-plus rank of the disk is its Boolean
rank, hence the indicator rank. -/
theorem isLeast_maxPlusFactor (F : Type*) [Field F] (ρ a b : ℝ) :
    ∃ r : ℕ, (disk F ρ a b).eRank = r ∧ IsLeast {k | MaxPlusFactor (tropicalDisk ρ a b) k} r := by
  refine ⟨_, eRank_disk F ρ a b, ?_⟩
  simp only [maxPlusFactor_iff]
  exact isLeast_booleanCover ρ a b

/-- The chord of row `i`. -/
def chord (ρ a b : ℝ) (i : ℤ) : Set ℤ := {j | (i, j) ∈ support ρ a b}

lemma finite_chord (ρ a b : ℝ) (i : ℤ) : (chord ρ a b i).Finite :=
  ((finite_support ρ a b).image Prod.snd).subset fun j hj => ⟨(i, j), hj, rfl⟩

/-- Each row of the disk is a single run. -/
theorem chord_ordConnected (ρ a b : ℝ) (i : ℤ) : (chord ρ a b i).OrdConnected := by
  refine ⟨fun x hx y hy z hz => ?_⟩
  have h1 : ((i : ℝ) - a) ^ 2 + ((x : ℝ) - b) ^ 2 ≤ ρ ^ 2 := hx
  have h2 : ((i : ℝ) - a) ^ 2 + ((y : ℝ) - b) ^ 2 ≤ ρ ^ 2 := hy
  have h3 : (x : ℝ) ≤ z := by exact_mod_cast hz.1
  have h4 : (z : ℝ) ≤ y := by exact_mod_cast hz.2
  show ((i : ℝ) - a) ^ 2 + ((z : ℝ) - b) ^ 2 ≤ ρ ^ 2
  rcases le_total (z : ℝ) b with h | h <;> nlinarith

/-- Two rows of equal length coincide. -/
theorem chord_eq_of_ncard_eq {i i' : ℤ} (h : (chord ρ a b i).ncard = (chord ρ a b i').ncard) :
    chord ρ a b i = chord ρ a b i' := by
  rcases support_nested ρ a b i i' with h1 | h1
  · exact Set.eq_of_subset_of_ncard_le h1 h.ge (finite_chord _ _ _ _)
  · exact (Set.eq_of_subset_of_ncard_le h1 h.le (finite_chord _ _ _ _)).symm

/-- The indicator rank is the number of distinct (positive) horizontal chord lengths. -/
theorem ncard_chord_lengths (F : Type*) [Field F] (ρ a b : ℝ) :
    (disk F ρ a b).eRank = {n : ℕ | 0 < n ∧ ∃ i, (chord ρ a b i).ncard = n}.ncard := by
  rw [eRank_disk]
  obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ a b
  have h1 : {n : ℕ | 0 < n ∧ ∃ i, (chord ρ a b i).ncard = n} =
      Set.range fun p => (chord ρ a b (e p)).ncard := by
    ext n
    constructor
    · rintro ⟨h0, i, rfl⟩
      obtain ⟨j, hj⟩ := (Set.ncard_pos (finite_chord _ _ _ _)).1 h0
      obtain ⟨q, hq⟩ := exists_row_eq hef hj
      exact ⟨q, congrArg Set.ncard (Set.ext fun j' => (hq j').symm)⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(Set.ncard_pos (finite_chord _ _ _ _)).2 ⟨f p, (hef p p).2 le_rfl⟩, e p, rfl⟩
  have hinj : Function.Injective fun p => (chord ρ a b (e p)).ncard := by
    intro p q h
    have h2 := chord_eq_of_ncard_eq h
    have h3 : f p ∈ chord ρ a b (e q) := h2 ▸ (hef p p).2 le_rfl
    have h4 : f q ∈ chord ρ a b (e p) := h2 ▸ (hef q q).2 le_rfl
    exact le_antisymm ((hef q p).1 h3) ((hef p q).1 h4)
  rw [h1, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ, Nat.card_fin]

end LatticeDisk
