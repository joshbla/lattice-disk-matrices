import LatticeDisk.Support.DiskTermRank

/-!
# Symmetric and positive semidefinite fillings (`prop:sym-psd`)
-/

open Matrix

namespace LatticeDisk

variable {a : ℝ} {R : ℕ}

/-- The unordered pairs `{i, j}` with `(i, j)` in the pattern: the free entries of a symmetric
filling. -/
def symSupport (S : Set (ℤ × ℤ)) : Set (Sym2 ℤ) := (fun p => s(p.1, p.2)) '' S

lemma support_symm {i j : ℤ} : (i, j) ∈ support R a a ↔ (j, i) ∈ support R a a := by
  simp [support, add_comm]

lemma anti_mem_Icc {i : ℤ} (h : i ∈ Finset.Icc (-(R : ℤ) + 1) R) :
    anti R i ∈ Finset.Icc (-(R : ℤ) + 1) R := by
  rw [Finset.mem_Icc] at h ⊢; unfold anti; split_ifs <;> omega

lemma anti_anti {i : ℤ} (h : i ∈ Finset.Icc (-(R : ℤ) + 1) R) : anti R (anti R i) = i := by
  rw [Finset.mem_Icc] at h; unfold anti; split_ifs <;> omega

/-- `prop:sym-psd`(a): generic real symmetric fillings of `D_R(a, a)` attain the term rank `2R`.
A symmetric matrix is `fun i j => x s(i, j)`; the polynomial `P` has one variable for each
unordered pair in the support, and its nonvanishing locus contains a symmetric filling. -/
theorem generic_symmetric (hR : 1 ≤ R) (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2) :
    termRank (support R a a) = 2 * R ∧
    ∃ P : MvPolynomial (symSupport (support R a a)) ℝ,
      (∀ x : Sym2 ℤ → ℝ, IsFilling (support R a a) (fun i j => x s(i, j)) →
        MvPolynomial.eval (fun z : symSupport (support R a a) => x z) P ≠ 0 →
        Matrix.eRank (fun i j => x s(i, j) : Matrix ℤ ℤ ℝ) = termRank (support R a a)) ∧
      ∃ x : Sym2 ℤ → ℝ, IsFilling (support R a a) (fun i j => x s(i, j)) ∧
        MvPolynomial.eval (fun z : symSupport (support R a a) => x z) P ≠ 0 := by
  classical
  have hτ := (symmetric_centre hR a).2.2
  refine ⟨hτ, ?_⟩
  set S := support R a a with hS
  have hSfin : S.Finite := finite_support _ _ _
  let I := Finset.Icc (-(R : ℤ) + 1) R
  let T : Matrix I I (MvPolynomial (symSupport S) ℝ) := Matrix.of fun i j =>
    if h : (i.1, j.1) ∈ S then MvPolynomial.X ⟨s(i.1, j.1), _, h, rfl⟩ else 0
  have hT : ∀ x : symSupport S → ℝ, MvPolynomial.eval x T.det =
      (Matrix.of fun i j : I => if h : (i.1, j.1) ∈ S then x ⟨s(i.1, j.1), _, h, rfl⟩ else 0).det := by
    intro x
    rw [RingHom.map_det]
    congr 1
    ext p q
    simp only [T, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs <;> simp
  let σ : Equiv.Perm I :=
    { toFun := fun i => ⟨anti R i, anti_mem_Icc i.2⟩
      invFun := fun i => ⟨anti R i, anti_mem_Icc i.2⟩
      left_inv := fun i => Subtype.ext (anti_anti i.2)
      right_inv := fun i => Subtype.ext (anti_anti i.2) }
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hmem : ∀ i : I, (i.1, anti R i.1) ∈ S := fun i =>
    anti_mem_support h0 le_rfl h1 (Finset.mem_Icc.1 i.2) fun _ => by nlinarith
  have hP : T.det ≠ 0 := by
    intro h
    have h2 := hT fun z => if ∃ i ∈ I, z.1 = s(i, anti R i) then 1 else 0
    rw [h, map_zero] at h2
    have h3 : (Matrix.of fun i j : I => if h : (i.1, j.1) ∈ S then
        (if ∃ k ∈ I, s(i.1, j.1) = s(k, anti R k) then (1 : ℝ) else 0) else 0)
        = (1 : Matrix I I ℝ).submatrix σ id := by
      ext i j
      rw [Matrix.of_apply, Matrix.submatrix_apply, Matrix.one_apply]
      by_cases hij : σ i = j
      · subst hij
        have h4 : ∃ k ∈ I, s(i.1, (σ i).1) = s(k, anti R k) := ⟨i, i.2, rfl⟩
        rw [dif_pos (show (i.1, (σ i).1) ∈ S from hmem i), if_pos h4]; simp
      · have h4 : ¬ ∃ k ∈ I, s(i.1, j.1) = s(k, anti R k) := by
          rintro ⟨k, hk, h5⟩
          rcases Sym2.eq_iff.1 h5 with ⟨h6, h7⟩ | ⟨h6, h7⟩
          · exact hij (Subtype.ext (by show anti R i.1 = j.1; rw [h6, h7]))
          · exact hij (Subtype.ext (by show anti R i.1 = j.1; rw [h6, h7, anti_anti hk]))
        rw [if_neg h4]; simp [hij]
    simp only [h3, Matrix.det_permute, Matrix.det_one, mul_one] at h2
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h4 | h4 <;> simp [h4] at h2
  refine ⟨T.det, fun x hx hne => ?_, ?_⟩
  · refine le_antisymm (eRank_le_termRank hSfin fun i j => (hx i j).1) ?_
    rw [hT] at hne
    have h2 : (Matrix.submatrix (fun i j => x s(i, j) : Matrix ℤ ℤ ℝ) (Subtype.val : I → ℤ)
        (Subtype.val : I → ℤ)).det ≠ 0 := by
      convert hne using 2
      ext i j
      rw [Matrix.of_apply]
      change x s(i.1, j.1) = _
      split_ifs with h
      · rfl
      · exact not_not.1 fun h' => h ((hx _ _).1 h')
    have h3 := (isUnit_iff_eRank_eq _).1 ((Matrix.isUnit_iff_isUnit_det _).2 h2.isUnit)
    have h4 := eRank_submatrix_le (fun i j => x s(i, j) : Matrix ℤ ℤ ℝ) (Subtype.val : I → ℤ)
        (Subtype.val : I → ℤ)
    rw [h3, Fintype.card_coe, card_Icc_anti] at h4
    rw [hτ]; exact h4
  · have : Finite (symSupport S) := hSfin.image _
    have := Fintype.ofFinite (symSupport S)
    have h : T.det * ∏ s : symSupport S, MvPolynomial.X s ≠ 0 :=
      mul_ne_zero hP (Finset.prod_ne_zero_iff.2 fun s _ => MvPolynomial.X_ne_zero s)
    obtain ⟨y, hy⟩ : ∃ y : symSupport S → ℝ,
        MvPolynomial.eval y (T.det * ∏ s : symSupport S, MvPolynomial.X s) ≠ 0 := by
      by_contra! h'
      exact h (MvPolynomial.funext fun x => by rw [h' x, map_zero])
    rw [map_mul, map_prod] at hy
    have h1 := left_ne_zero_of_mul hy
    have h2 := Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hy)
    refine ⟨fun z => if h : z ∈ symSupport S then y ⟨z, h⟩ else 0, fun i j => ?_, ?_⟩
    · have h3 : s(i, j) ∈ symSupport S ↔ (i, j) ∈ S := by
        constructor
        · rintro ⟨⟨k, l⟩, hkl, h4⟩
          rcases Sym2.eq_iff.1 h4 with ⟨h5, h6⟩ | ⟨h5, h6⟩
          · simp only at h5 h6; subst h5 h6; exact hkl
          · simp only at h5 h6; subst h5 h6; exact support_symm.1 hkl
        · exact fun h => ⟨_, h, rfl⟩
      by_cases h : s(i, j) ∈ symSupport S
      · have := h2 ⟨_, h⟩ (Finset.mem_univ _)
        rw [MvPolynomial.eval_X] at this
        simp only [dif_pos h, ← h3, h, iff_true]
        exact this
      · simp only [dif_neg h, ← h3, h]; simp
    · convert h1 using 3 with z
      simp

/-- `prop:sym-psd`(b): no real symmetric filling of the minimal box of `D_R(a, a)` is positive
semidefinite if `R ≥ 2`, or if `R = 1` and `a < 1 - 1 / √2`. (Mathlib's `PosSemidef` includes
symmetry.) -/
theorem not_posSemidef (h0 : 0 ≤ a) (h1 : a ≤ 1 / 2)
    (h : 2 ≤ R ∨ (R = 1 ∧ a < 1 - 1 / Real.sqrt 2))
    {A : Matrix (rows (support R a a)) (rows (support R a a)) ℝ}
    (hA : IsFilling (squareBox (support R a a)) A) : ¬ A.PosSemidef := by
  intro hpsd
  have hR' : (1 : ℝ) ≤ R := by
    rcases h with h | ⟨h, -⟩
    · exact_mod_cast (by omega : 1 ≤ R)
    · simp [h]
  have h2 : ((R : ℤ), (0 : ℤ)) ∈ support R a a := by
    show (((R : ℤ) : ℝ) - a) ^ 2 + (((0 : ℤ) : ℝ) - a) ^ 2 ≤ (R : ℝ) ^ 2
    push_cast; nlinarith
  have h3 : ((R : ℤ), (R : ℤ)) ∉ support R a a := by
    show ¬ (((R : ℤ) : ℝ) - a) ^ 2 + (((R : ℤ) : ℝ) - a) ^ 2 ≤ (R : ℝ) ^ 2
    push_cast
    rw [not_le]
    rcases h with h | ⟨h, h'⟩
    · have : (2 : ℝ) ≤ R := by exact_mod_cast h
      nlinarith
    · have h4 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      have h5 : 0 < 1 / Real.sqrt 2 := by positivity
      rw [h]; push_cast
      nlinarith
  let i : rows (support R a a) := ⟨R, mem_rows.2 ⟨0, h2⟩⟩
  let j : rows (support R a a) := ⟨0, mem_rows.2 ⟨R, support_symm.1 h2⟩⟩
  have h4 : A i i = 0 := not_not.1 fun h => h3 ((hA i i).1 h)
  have h5 : A i j ≠ 0 := (hA i j).2 h2
  have h6 : A j i = A i j := by simpa using congrFun (congrFun hpsd.isHermitian i) j
  have h7 := (hpsd.submatrix ![i, j]).det_nonneg
  rw [Matrix.det_fin_two] at h7
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h4, h6] at h7
  have := mul_self_pos.2 h5
  linarith

end LatticeDisk
