import LatticeDisk.Support.TermRank

/-!
# Fillings of a finite zero pattern

For every finite zero pattern: fillings have rank at most the term rank, the term rank is attained
over every field with at least three elements and generically, and the ranks between two attained
ranks are attained.
-/

open Matrix

namespace LatticeDisk

variable {α β F : Type*} [Field F]

/-- `A` is a filling of the pattern `S`: its nonzero entries are exactly the positions in `S`. -/
def IsFilling (S : Set (α × β)) (A : Matrix α β F) : Prop :=
  ∀ i j, A i j ≠ 0 ↔ (i, j) ∈ S

lemma exists_ne_zero_ne_one (hF : 3 ≤ ENat.card F) : ∃ c : F, c ≠ 0 ∧ c ≠ 1 := by
  classical
  by_contra! h
  have h1 : (Set.univ : Set F) ⊆ ({0, 1} : Finset F) := fun x _ => by
    by_cases hx : x = 0
    · simp [hx]
    · simp [h x hx]
  have h2 := Set.encard_le_encard h1
  rw [Set.encard_univ, Set.encard_coe_eq_coe_finsetCard] at h2
  have h3 := hF.trans (h2.trans (Nat.cast_le.2 Finset.card_le_two))
  norm_num at h3

lemma rank_fin_of_det_ne_zero {n : ℕ} {B : Matrix (Fin n) (Fin n) F} (h : B.det ≠ 0) :
    B.rank = n := by
  simpa using Matrix.rank_of_isUnit B ((Matrix.isUnit_iff_isUnit_det B).2 h.isUnit)

/-- A nonzero minor bounds the rank from below. -/
lemma le_eRank_of_det_ne_zero {A : Matrix α β F} {n : ℕ} {e : Fin n → α} {f : Fin n → β}
    (h : (A.submatrix e f).det ≠ 0) : (n : ℕ∞) ≤ A.eRank := by
  refine le_trans ?_ (eRank_submatrix_le A e f)
  have h1 : (A.submatrix e f).eRank.toNat = n := by
    rw [eRank_toNat_eq_rank, rank_fin_of_det_ne_zero h]
  have h2 : (A.submatrix e f).eRank ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (eRank_le_card_width (A.submatrix e f))
  rw [← ENat.natCast_toNat h2, h1]

/-- A matrix with finite support has a square nonsingular submatrix of size its rank. -/
lemma exists_minor {S : Set (α × β)} (hS : S.Finite) {A : Matrix α β F}
    (hA : ∀ i j, A i j ≠ 0 → (i, j) ∈ S) :
    ∃ (n : ℕ) (e : Fin n → α) (f : Fin n → β), (A.submatrix e f).det ≠ 0 ∧
      A.eRank = n := by
  classical
  obtain ⟨κ, g, hg, hspan, hli⟩ := exists_linearIndependent' F A.col
  have hκ : Finite κ := by
    have hr : ∀ k, g k ∈ cols S := fun k => by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 (hli.ne_zero k)
      exact mem_cols.2 ⟨i, hA _ _ hi⟩
    have : Finite (cols S) := hS.image _
    exact Finite.of_injective (fun k => (⟨g k, hr k⟩ : cols S))
      fun k l h => hg (congrArg Subtype.val h)
  have := Fintype.ofFinite κ
  have hrank : A.eRank = (Fintype.card κ : ℕ) := by
    rw [eRank, cRank, ← hspan]
    have h := rank_span hli
    have h2 := congrArg Cardinal.toENat (Cardinal.mk_range_eq_of_injective hli.injective)
    rw [h]
    simp only [Cardinal.toENat_lift] at h2
    rw [h2]; simp
  have hfin : Finite (rows S) := hS.image _
  have := Fintype.ofFinite (rows S)
  let B : Matrix (rows S) κ F := A.submatrix Subtype.val g
  have hB : LinearIndependent F B.col := by
    rw [Fintype.linearIndependent_iff] at hli ⊢
    intro c hc
    refine hli c (funext fun i => ?_)
    by_cases hi : i ∈ rows S
    · simpa [B, Finset.sum_apply] using congrFun hc ⟨i, hi⟩
    · have : ∀ j, A i j = 0 := fun j => by
        by_contra h
        exact hi (mem_rows.2 ⟨j, hA _ _ h⟩)
      simp [Finset.sum_apply, this]
  have hBr : B.rank = Fintype.card κ := by
    rw [rank_eq_finrank_span_cols]
    exact finrank_span_eq_card hB
  obtain ⟨κ', g', hg', hspan', hli'⟩ := exists_linearIndependent' F B.row
  have : Finite κ' := Finite.of_injective g' hg'
  have := Fintype.ofFinite κ'
  have hcard : Fintype.card κ' = Fintype.card κ := by
    rw [← hBr, rank_eq_finrank_span_row, ← hspan']
    exact (finrank_span_eq_card hli').symm
  let e₁ := (Fintype.equivFin κ').symm
  let e₂ := ((Fintype.equivFin κ).trans (finCongr hcard.symm)).symm
  refine ⟨Fintype.card κ', fun p => (g' (e₁ p)).1, fun p => g (e₂ p), ?_, by rw [hrank, hcard]⟩
  have h3 : LinearIndependent F (A.submatrix (fun p => (g' (e₁ p)).1) (fun p => g (e₂ p))).row := by
    have h4 : LinearIndependent F (fun p => B.row (g' (e₁ p))) := hli'.comp e₁ e₁.injective
    exact h4.map' (LinearEquiv.funCongrLeft F F e₂).toLinearMap (LinearEquiv.ker _)
  exact ((Matrix.isUnit_iff_isUnit_det _).1 (linearIndependent_rows_iff_isUnit.1 h3)).ne_zero

/-- Every matrix supported in a finite pattern has rank at most the term rank. -/
theorem eRank_le_termRank {S : Set (α × β)} (hS : S.Finite) {A : Matrix α β F}
    (hA : ∀ i j, A i j ≠ 0 → (i, j) ∈ S) : A.eRank ≤ termRank S := by
  obtain ⟨n, e, f, hdet, hr⟩ := exists_minor hS hA
  rw [hr, Nat.cast_le]
  have hinj1 : Function.Injective e := by
    intro p q h
    by_contra hpq
    exact hdet (Matrix.det_zero_of_row_eq hpq (by ext k; simp [h]))
  have hinj2 : Function.Injective f := by
    intro p q h
    by_contra hpq
    exact hdet (Matrix.det_zero_of_column_eq hpq (by intro k; simp [h]))
  rw [Matrix.det_apply] at hdet
  obtain ⟨σ, -, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdet
  have hprod : ∏ i, A.submatrix e f (σ i) i ≠ 0 := fun h => hσ (by rw [h, smul_zero])
  have := le_termRank_of_injOn hS Finset.univ (fun i => e (σ i)) f
    (hinj1.comp σ.injective).injOn hinj2.injOn
    fun i _ => hA _ _ (Finset.prod_ne_zero_iff.1 hprod i (Finset.mem_univ i))
  simpa using this

lemma exists_matching_fin {S : Set (α × β)} (hS : S.Finite) :
    ∃ (e : Fin (termRank S) → α) (f : Fin (termRank S) → β), Function.Injective e ∧
      Function.Injective f ∧ ∀ p, (e p, f p) ∈ S := by
  obtain ⟨M, h1, h2, h3⟩ := exists_matching_card_eq hS
  let g := (M.equivFinOfCardEq h3).symm
  refine ⟨fun p => (g p).1.1, fun p => (g p).1.2, fun p q h => ?_, fun p q h => ?_,
    fun p => h1 (g p).2⟩
  · exact g.injective (Subtype.ext (h2.1 (g p).2 (g q).2 h))
  · exact g.injective (Subtype.ext (h2.2 (g p).2 (g q).2 h))

/-- The case of the Combinatorial Nullstellensatz needed here: a pattern containing the diagonal
has a nonsingular filling with entries from any two distinct values. -/
lemma exists_det_ne_zero {u v : F} (huv : u ≠ v) : ∀ (n : ℕ) (Z : Fin n → Fin n → Prop),
    (∀ i, Z i i) → ∃ C : Matrix (Fin n) (Fin n) F,
      (∀ i j, Z i j → C i j = u ∨ C i j = v) ∧ (∀ i j, ¬ Z i j → C i j = 0) ∧ C.det ≠ 0 := by
  classical
  intro n
  induction n with
  | zero => exact fun Z _ => ⟨0, by simp, by simp, by simp⟩
  | succ n ih =>
    intro Z hZ
    obtain ⟨C, h1, h2, h3⟩ := ih (fun i j => Z i.succ j.succ) fun i => hZ _
    let B : F → Matrix (Fin (n + 1)) (Fin (n + 1)) F := fun x => Matrix.of
      (Fin.cons (Fin.cons x fun j => if Z 0 j.succ then u else 0)
        fun i => Fin.cons (if Z i.succ 0 then u else 0) (C i))
    have hdet : ∀ x, (B x).det = x * C.det + ((B 0).det) := by
      intro x
      rw [Matrix.det_succ_row_zero, Matrix.det_succ_row_zero, Fin.sum_univ_succ,
        Fin.sum_univ_succ]
      have e1 : ∀ x, (B x).submatrix Fin.succ (Fin.succAbove 0) = C := by
        intro x; ext i j; simp [B]
      have e2 : ∀ (x : F) (j : Fin n), (B x).submatrix Fin.succ (Fin.succAbove j.succ)
          = (B 0).submatrix Fin.succ (Fin.succAbove j.succ) := by
        intro x j; ext i k; simp [B]
      have e3 : ∀ (x : F) (j : Fin n), B x 0 j.succ = B 0 0 j.succ := by
        intro x j; simp [B]
      have e4 : ∀ x, B x 0 0 = x := by intro x; simp [B]
      simp only [e1, e2 x, e3 x, e4]
      simp
    have hmain : ∀ x, (x = u ∨ x = v) → (B x).det ≠ 0 → ∃ C : Matrix (Fin (n + 1)) (Fin (n + 1)) F,
        (∀ i j, Z i j → C i j = u ∨ C i j = v) ∧ (∀ i j, ¬ Z i j → C i j = 0) ∧ C.det ≠ 0 := by
      intro x hx hd
      refine ⟨B x, fun i j => ?_, fun i j => ?_, hd⟩
      · refine Fin.cases (Fin.cases ?_ ?_ j) (fun i => Fin.cases ?_ ?_ j) i
        · intro _; simpa [B] using hx
        · intro j h; simp [B, h]
        · intro h; simp [B, h]
        · intro j h; simpa [B] using h1 i j h
      · refine Fin.cases (Fin.cases ?_ ?_ j) (fun i => Fin.cases ?_ ?_ j) i
        · intro h; exact absurd (hZ 0) h
        · intro j h; simp [B, h]
        · intro h; simp [B, h]
        · intro j h; simpa [B] using h2 i j h
    by_cases hu : (B u).det = 0
    · refine hmain v (Or.inr rfl) fun hv => huv ?_
      rw [hdet] at hu hv
      exact mul_right_cancel₀ h3 (add_right_cancel (hu.trans hv.symm))
    · exact hmain u (Or.inl rfl) hu

/-- The term rank is attained by a filling with entries from any two distinct nonzero values. -/
theorem exists_filling_eRank_eq_termRank {S : Set (α × β)} (hS : S.Finite) {u v : F}
    (hu : u ≠ 0) (hv : v ≠ 0) (huv : u ≠ v) :
    ∃ A : Matrix α β F, IsFilling S A ∧ (∀ i j, (i, j) ∈ S → A i j = u ∨ A i j = v) ∧
      A.eRank = termRank S := by
  classical
  obtain ⟨e, f, he, hf, hef⟩ := exists_matching_fin hS
  obtain ⟨C, h1, h2, h3⟩ := exists_det_ne_zero huv _ (fun p q => (e p, f q) ∈ S) hef
  let A : Matrix α β F := fun i j =>
    if h : ∃ pq : Fin (termRank S) × Fin (termRank S), e pq.1 = i ∧ f pq.2 = j then
      C h.choose.1 h.choose.2 else if (i, j) ∈ S then u else 0
  have hAC : ∀ p q, A (e p) (f q) = C p q := by
    intro p q
    have h : ∃ pq : Fin (termRank S) × Fin (termRank S), e pq.1 = e p ∧ f pq.2 = f q :=
      ⟨(p, q), rfl, rfl⟩
    simp only [A, dif_pos h]
    rw [he h.choose_spec.1, hf h.choose_spec.2]
  have hval : ∀ i j, (i, j) ∈ S → A i j = u ∨ A i j = v := by
    intro i j hij
    by_cases h : ∃ pq : Fin (termRank S) × Fin (termRank S), e pq.1 = i ∧ f pq.2 = j
    · obtain ⟨⟨p, q⟩, rfl, rfl⟩ := h
      rw [hAC]; exact h1 p q hij
    · left; simp only [A, dif_neg h, if_pos hij]
  have hfill : IsFilling S A := by
    intro i j
    constructor
    · intro hne
      by_contra hij
      apply hne
      by_cases h : ∃ pq : Fin (termRank S) × Fin (termRank S), e pq.1 = i ∧ f pq.2 = j
      · obtain ⟨⟨p, q⟩, rfl, rfl⟩ := h
        rw [hAC]; exact h2 p q hij
      · simp only [A, dif_neg h, if_neg hij]
    · intro hij
      rcases hval i j hij with h | h <;> rw [h] <;> assumption
  refine ⟨A, hfill, hval, le_antisymm (eRank_le_termRank hS fun i j => (hfill i j).1) ?_⟩
  refine le_eRank_of_det_ne_zero (e := e) (f := f) ?_
  rwa [show A.submatrix e f = C from by ext p q; exact hAC p q]

/-- Generic fillings attain the term rank: some nonzero polynomial in the entries (one variable
for each position of `S`) is nonzero only at fillings of rank `termRank S`. -/
theorem generic_eRank_eq_termRank (F : Type*) [Field F] {S : Set (α × β)} (hS : S.Finite) :
    ∃ P : MvPolynomial S F, P ≠ 0 ∧ ∀ A : Matrix α β F, IsFilling S A →
      MvPolynomial.eval (fun p : S => A p.1.1 p.1.2) P ≠ 0 → A.eRank = termRank S := by
  classical
  obtain ⟨e, f, he, hf, hef⟩ := exists_matching_fin hS
  let T : Matrix (Fin (termRank S)) (Fin (termRank S)) (MvPolynomial S F) := Matrix.of fun p q =>
    if h : (e p, f q) ∈ S then MvPolynomial.X ⟨(e p, f q), h⟩ else 0
  have hT : ∀ x : S → F, MvPolynomial.eval x T.det =
      (Matrix.of fun p q => if h : (e p, f q) ∈ S then x ⟨(e p, f q), h⟩ else 0).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext p q
    simp only [T, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  refine ⟨T.det, fun h0 => ?_, fun A hA hne => ?_⟩
  · have h1 := hT fun s => if ∃ p, s.1 = (e p, f p) then 1 else 0
    rw [h0, map_zero] at h1
    refine one_ne_zero (α := F) ?_
    rw [h1, ← Matrix.det_one (n := Fin (termRank S))]
    congr 1
    ext p q
    by_cases hpq : p = q
    · subst hpq
      have : ∃ r, e p = e r ∧ f p = f r := ⟨p, rfl, rfl⟩
      simp [hef, this]
    · have : ¬ ∃ r, e p = e r ∧ f q = f r := by
        rintro ⟨r, h1, h2⟩
        exact hpq ((he h1).trans (hf h2).symm)
      simp [this, Matrix.one_apply_ne hpq]
  · refine le_antisymm (eRank_le_termRank hS fun i j => (hA i j).1)
      (le_eRank_of_det_ne_zero (e := e) (f := f) ?_)
    rw [hT] at hne
    convert hne using 2
    ext p q
    simp only [Matrix.submatrix_apply, Matrix.of_apply]
    split_ifs with h
    · rfl
    · exact not_not.1 fun h' => h ((hA _ _).1 h')

/-- Over an infinite field, every nonzero polynomial in the entries is nonzero at some filling, so
the generic locus in `generic_eRank_eq_termRank` is nonempty. -/
theorem exists_filling_eval_ne_zero [Infinite F] {S : Set (α × β)} (hS : S.Finite)
    {P : MvPolynomial S F} (hP : P ≠ 0) :
    ∃ A : Matrix α β F, IsFilling S A ∧
      MvPolynomial.eval (fun p : S => A p.1.1 p.1.2) P ≠ 0 := by
  classical
  have : Finite S := hS
  have := Fintype.ofFinite S
  have h : P * ∏ s : S, MvPolynomial.X s ≠ 0 :=
    mul_ne_zero hP (Finset.prod_ne_zero_iff.2 fun s _ => MvPolynomial.X_ne_zero s)
  obtain ⟨x, hx⟩ : ∃ x : S → F, MvPolynomial.eval x (P * ∏ s : S, MvPolynomial.X s) ≠ 0 := by
    by_contra! h'
    exact h (MvPolynomial.funext fun x => by rw [h' x, map_zero])
  rw [map_mul, map_prod] at hx
  have h1 := left_ne_zero_of_mul hx
  have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hx)
  refine ⟨fun i j => if h : (i, j) ∈ S then x ⟨(i, j), h⟩ else 0, fun i j => ?_, ?_⟩
  · by_cases h : (i, j) ∈ S
    · simpa [h] using h2 ⟨(i, j), h⟩ (Finset.mem_univ _)
    · simp [h]
  · convert h1 using 3 with s
    simp

lemma finrank_range_add_le {n : ℕ} (f g : (Fin n → F) →ₗ[F] (Fin n → F)) :
    Module.finrank F (LinearMap.range (f + g)) ≤
      Module.finrank F (LinearMap.range f) + Module.finrank F (LinearMap.range g) := by
  refine (Submodule.finrank_mono (t := LinearMap.range f ⊔ LinearMap.range g) ?_).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, rfl⟩
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

lemma rank_add_vecMulVec_le {n : ℕ} (A : Matrix (Fin n) (Fin n) F) (u v : Fin n → F) :
    (A + vecMulVec u v).rank ≤ A.rank + 1 := by
  have h1 := finrank_range_add_le A.mulVecLin (vecMulVec u v).mulVecLin
  rw [← Matrix.mulVecLin_add] at h1
  exact h1.trans (Nat.add_le_add_left (rank_vecMulVec_le _ _) _)

/-- Changing one entry changes the rank by at most one. -/
lemma eRank_le_add_one {S : Set (α × β)} (hS : S.Finite) {A B : Matrix α β F}
    (hA : ∀ i j, A i j ≠ 0 → (i, j) ∈ S) (i₀ : α) (j₀ : β)
    (h : ∀ i j, (i, j) ≠ (i₀, j₀) → A i j = B i j) : A.eRank ≤ B.eRank + 1 := by
  classical
  obtain ⟨n, e, f, hdet, hr⟩ := exists_minor hS hA
  have h1 := rank_fin_of_det_ne_zero hdet
  have h2 : A.submatrix e f = B.submatrix e f + vecMulVec
      (fun p => if e p = i₀ then A i₀ j₀ - B i₀ j₀ else 0) (fun q => if f q = j₀ then 1 else 0) := by
    ext p q
    rw [Matrix.add_apply, vecMulVec_apply, submatrix_apply, submatrix_apply]
    by_cases hp : e p = i₀ <;> by_cases hq : f q = j₀
    · simp [hp, hq]
    · simp [hq, h (e p) (f q) (by simp [hq])]
    · simp [hp, h (e p) (f q) (by simp [hp])]
    · simp [hp, h (e p) (f q) (by simp [hp])]
  have h3 := rank_add_vecMulVec_le (B.submatrix e f)
    (fun p => if e p = i₀ then A i₀ j₀ - B i₀ j₀ else 0) (fun q => if f q = j₀ then 1 else 0)
  rw [← h2, h1] at h3
  have h4 : ((B.submatrix e f).rank : ℕ∞) ≤ B.eRank := by
    rw [← eRank_toNat_eq_rank]
    exact (ENat.natCast_toNat_le_self _).trans (eRank_submatrix_le B e f)
  rw [hr]
  calc (n : ℕ∞) ≤ ((B.submatrix e f).rank + 1 : ℕ) := by exact_mod_cast h3
    _ ≤ _ := by push_cast; gcongr

/-- Ranks between those of two fillings are attained by fillings. -/
theorem exists_filling_eRank_eq {S : Set (α × β)} (hS : S.Finite) {A B : Matrix α β F}
    (hA : IsFilling S A) (hB : IsFilling S B) {k : ℕ} (h1 : A.eRank ≤ k) (h2 : k ≤ B.eRank) :
    ∃ C : Matrix α β F, IsFilling S C ∧ C.eRank = k := by
  classical
  let mix : Finset (α × β) → Matrix α β F := fun T i j => if (i, j) ∈ T then B i j else A i j
  have hmix : ∀ T, IsFilling S (mix T) := fun T i j => by
    by_cases h : (i, j) ∈ T <;> simp only [mix, h, if_true, if_false]
    exacts [hB i j, hA i j]
  have key : ∀ T : Finset (α × β), (k : ℕ∞) ≤ (mix T).eRank →
      ∃ C : Matrix α β F, IsFilling S C ∧ C.eRank = k := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro h
      exact ⟨mix ∅, hmix ∅, le_antisymm (by simpa [mix] using h1) h⟩
    | insert p T hp ih =>
      intro h
      by_cases hk : (k : ℕ∞) ≤ (mix T).eRank
      · exact ih hk
      · refine ⟨_, hmix (insert p T), le_antisymm ?_ h⟩
        have h3 := eRank_le_add_one hS (fun i j => (hmix (insert p T) i j).1) p.1 p.2
          (B := mix T) fun i j hij => by simp [mix, Finset.mem_insert, show (i, j) ≠ p from hij]
        exact h3.trans (Order.add_one_le_of_lt (not_le.1 hk))
  refine key hS.toFinset (le_of_le_of_eq h2 (congrArg _ ?_))
  ext i j
  by_cases h : (i, j) ∈ S
  · simp [mix, h]
  · simp [mix, h, not_not.1 fun h' => h ((hA i j).1 h'), not_not.1 fun h' => h ((hB i j).1 h')]

end LatticeDisk
