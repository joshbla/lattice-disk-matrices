import LatticeDisk.Radial.Uniform
import LatticeDisk.Radial.Example
import LatticeDisk.Support.Fillings

/-!
# Nonvanishing polynomials that miss the generic rank

`thm:radial-nongeneric`(a) and `prop:cube-witness`.
-/

namespace LatticeDisk.Radial

open Finset Ferrers Polynomial

/-- A filling with no zero on the disk has rank at least the indicator rank. -/
theorem eRank_disk_le_radial {ρ a b : ℝ} (L : Type*) [Field L] [Algebra (centreField a b) L]
    (K : Type*) [Field K] {φ : L[X]}
    (h : ∀ i j : ℤ, (i, j) ∈ support ρ a b → radial L φ ρ a b i j ≠ 0) :
    (disk K ρ a b).eRank ≤ (radial L φ ρ a b).eRank := by
  classical
  obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ a b
  rw [eRank_disk]
  refine le_eRank_of_det_ne_zero (e := e) (f := f) ?_
  rw [Matrix.det_of_isLowerTriangular]
  · exact prod_ne_zero_iff.2 fun p _ => h _ _ ((hef p p).2 le_rfl)
  · intro p q hpq
    have : ¬ q ≤ p := not_le.2 hpq
    simp [radial, hef, this]

/-! ### `thm:radial-nongeneric`(a)(i) -/

/-- The paper's `s = ⌊R / √2⌋`. -/
noncomputable def sIdx (R : ℕ) : ℕ := ⌊(R : ℝ) / Real.sqrt 2⌋₊

lemma sIdx_spec (R : ℕ) : 2 * sIdx R ^ 2 ≤ R ^ 2 ∧ R ^ 2 < 2 * (sIdx R + 1) ^ 2 := by
  have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have h3 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h1 : (sIdx R : ℝ) * Real.sqrt 2 ≤ R := (le_div_iff₀ h2).1 (Nat.floor_le (by positivity))
  have h4 : (R : ℝ) < (sIdx R + 1) * Real.sqrt 2 := (div_lt_iff₀ h2).1 (Nat.lt_floor_add_one _)
  constructor
  · have := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, h3] at this
    exact_mod_cast (show (2 : ℝ) * (sIdx R : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 by linarith)
  · have := pow_lt_pow_left₀ h4 (Nat.cast_nonneg R) two_ne_zero
    rw [mul_pow, h3] at this
    exact_mod_cast (show (R : ℝ) ^ 2 < 2 * ((sIdx R : ℝ) + 1) ^ 2 by linarith)

lemma floor_spec (R : ℕ) : ⌊Real.sqrt 2 * (R : ℝ)⌋₊ = Nat.sqrt (2 * R ^ 2) := by
  have h : Real.sqrt 2 * (R : ℝ) = Real.sqrt ((2 * R ^ 2 : ℕ) : ℝ) := by
    push_cast
    rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (Nat.cast_nonneg R)]
  rw [h, Real.nat_floor_real_sqrt_eq_nat_sqrt]

lemma floor_cases (R : ℕ) : ⌊Real.sqrt 2 * (R : ℝ)⌋₊ = 2 * sIdx R ∨
    ⌊Real.sqrt 2 * (R : ℝ)⌋₊ = 2 * sIdx R + 1 := by
  obtain ⟨h1, h2⟩ := sIdx_spec R
  rw [floor_spec]
  have h3 : 2 * sIdx R ≤ Nat.sqrt (2 * R ^ 2) := Nat.le_sqrt'.2 (by nlinarith)
  have h4 : Nat.sqrt (2 * R ^ 2) < 2 * sIdx R + 2 := Nat.sqrt_lt'.2 (by nlinarith)
  omega

/-- **`thm:radial-nongeneric`(a)(i), the radii**: `s² + (s+1)² ≤ R² < 2 (s+1)²` holds exactly when
`⌊√2 R⌋` is odd. -/
theorem qualifying_iff (R : ℕ) :
    (sIdx R ^ 2 + (sIdx R + 1) ^ 2 ≤ R ^ 2 ∧ R ^ 2 < 2 * (sIdx R + 1) ^ 2) ↔
      Odd ⌊Real.sqrt 2 * (R : ℝ)⌋₊ := by
  have h0 := (sIdx_spec R).2
  have key : sIdx R ^ 2 + (sIdx R + 1) ^ 2 ≤ R ^ 2 ↔ 2 * sIdx R + 1 ≤ ⌊Real.sqrt 2 * (R : ℝ)⌋₊ := by
    rw [floor_spec, Nat.le_sqrt']
    have : (2 * sIdx R + 1) ^ 2 + 1 = 2 * (sIdx R ^ 2 + (sIdx R + 1) ^ 2) := by ring
    omega
  rw [key]
  rcases floor_cases R with h | h <;> rw [h]
  · simp
  · simp [h0]

/-- The first qualifying radii are `1, 4, 5, 7, 8, 11`. -/
theorem qualifying_list :
    ((Icc 1 11).filter fun R : ℕ => Odd ⌊Real.sqrt 2 * (R : ℝ)⌋₊) = {1, 4, 5, 7, 8, 11} := by
  simp_rw [floor_spec]
  decide +kernel

lemma mem_shape_origin {R i j : ℕ} : (i, j) ∈ shape R 0 0 ↔ i ^ 2 + j ^ 2 ≤ R ^ 2 := by
  have h := (one_not_half (Or.inl rfl : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2)).2
  rw [mem_shape, h, h]
  simp only [add_zero]
  exact_mod_cast Iff.rfl

/-- The enlarged shape `D̃ ∪ {(s + 1, s + 1)}`, in indices from `0`. -/
def enlarged (R s : ℕ) (hs : s ^ 2 + (s + 1) ^ 2 ≤ R ^ 2) : YoungDiagram where
  cells := insert (s + 1, s + 1)
    ((range (R + 1) ×ˢ range (R + 1)).filter fun p => p.1 ^ 2 + p.2 ^ 2 ≤ R ^ 2)
  isLowerSet := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ ⟨h1, h2⟩ h
    simp only [coe_insert, coe_filter, mem_product, mem_range, Set.mem_insert_iff, Prod.mk.injEq,
      Set.mem_ofPred_eq] at h ⊢
    simp only at h1 h2
    rcases h with ⟨rfl, rfl⟩ | ⟨⟨h3, h4⟩, h5⟩
    · by_cases hc : i' = s + 1 ∧ j' = s + 1
      · exact Or.inl hc
      · right
        have h6 : i' ^ 2 + j' ^ 2 ≤ R ^ 2 := by
          rcases (show i' ≤ s ∨ j' ≤ s by omega) with h | h
          · nlinarith [Nat.pow_le_pow_left h 2, Nat.pow_le_pow_left h2 2]
          · nlinarith [Nat.pow_le_pow_left h 2, Nat.pow_le_pow_left h1 2]
        have h7 : i' ≤ R := by nlinarith
        have h8 : j' ≤ R := by nlinarith
        exact ⟨⟨by omega, by omega⟩, h6⟩
    · right
      have := Nat.pow_le_pow_left h1 2
      have := Nat.pow_le_pow_left h2 2
      exact ⟨⟨by omega, by omega⟩, by omega⟩

lemma mem_enlarged {R s i j : ℕ} {hs : s ^ 2 + (s + 1) ^ 2 ≤ R ^ 2} :
    (i, j) ∈ enlarged R s hs ↔ (i = s + 1 ∧ j = s + 1) ∨ i ^ 2 + j ^ 2 ≤ R ^ 2 := by
  rw [← YoungDiagram.mem_cells]
  simp only [enlarged, mem_insert, mem_filter, mem_product, mem_range, Prod.mk.injEq]
  constructor
  · tauto
  · rintro (h | h)
    · exact Or.inl h
    · have h7 : i ≤ R := by nlinarith
      have h8 : j ≤ R := by nlinarith
      exact Or.inr ⟨⟨by omega, by omega⟩, h⟩

/-- **Theorem `thm:radial-nongeneric`(a)(i), the counterexample.** At `(0, 0)` and every `R ≥ 1` with
`⌊√2 R⌋` odd, `φ(t) = 2 (s + 1)² - t` is positive on the disk and `A(φ)` has rank `r`. -/
theorem linear_counterexample {R : ℕ} (hR : 1 ≤ R) (hodd : Odd ⌊Real.sqrt 2 * (R : ℝ)⌋₊)
    (K : Type*) [Field K] :
    (∀ i j : ℤ, (i, j) ∈ support R 0 0 →
      0 < radial ℝ (C (2 * ((sIdx R : ℝ) + 1) ^ 2) - X) R 0 0 i j) ∧
    (radial ℝ (C (2 * ((sIdx R : ℝ) + 1) ^ 2) - X) R 0 0).eRank = (disk K R 0 0).eRank := by
  classical
  obtain ⟨hs1, hs2⟩ := (qualifying_iff R).2 hodd
  obtain ⟨s, hs⟩ : ∃ s, s = sIdx R := ⟨_, rfl⟩
  have hf : ⌊Real.sqrt 2 * (R : ℝ)⌋₊ = 2 * s + 1 := by
    rw [hs]
    rcases floor_cases R with h | h
    · rw [h] at hodd; exact absurd hodd (by simp)
    · exact h
  rw [← hs] at hs1 hs2 ⊢
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / 2) := ⟨le_rfl, by norm_num⟩
  have hpos : ∀ i j : ℤ, (i, j) ∈ support R 0 0 →
      0 < radial ℝ (C (2 * ((s : ℝ) + 1) ^ 2) - X) R 0 0 i j := by
    intro i j hij
    rw [radial_real_apply, if_pos hij]
    have h1 : ((i : ℝ) - 0) ^ 2 + ((j : ℝ) - 0) ^ 2 ≤ (R : ℝ) ^ 2 := hij
    have h2 : (R : ℝ) ^ 2 < 2 * ((s : ℝ) + 1) ^ 2 := by exact_mod_cast hs2
    simp only [eval_sub, eval_C, eval_X]
    linarith
  refine ⟨hpos, le_antisymm ?_ (eRank_disk_le_radial ℝ K fun i j h => (hpos i j h).ne')⟩
  rw [eRank_radial ℝ h0 h0, eRank_disk_origin K hR, hf]
  have hN : numRows R 0 0 = R + 1 := numRows_origin R
  have hM : numCols R 0 0 = R + 1 := by rw [← numRows_swap]; exact numRows_origin R
  have hx := (one_not_half (Or.inl rfl : (0 : ℝ) = 0 ∨ (0 : ℝ) = 1 / 2)).2
  have hu : ∀ k, algebraMap (centreField 0 0) ℝ (rowSq 0 0 k) = (k : ℝ) ^ 2 := fun k => by
    change (rowSq 0 0 k : ℝ) = _
    rw [coe_rowSq h0, hx, add_zero]
  have hv : ∀ k, algebraMap (centreField 0 0) ℝ (colSq 0 0 k) = (k : ℝ) ^ 2 := fun k => by
    change (colSq 0 0 k : ℝ) = _
    rw [coe_colSq h0, hx, add_zero]
  -- the extra cell carries the value `φ(2 (s + 1)²) = 0`
  have heq : reduced ℝ (C (2 * ((s : ℝ) + 1) ^ 2) - X) R 0 0 =
      kernel (enlarged R s hs1) (C (2 * ((s : ℝ) + 1) ^ 2) - X)
        (fun i => algebraMap (centreField 0 0) ℝ (rowSq 0 0 i))
        (fun j => algebraMap (centreField 0 0) ℝ (colSq 0 0 j)) := by
    ext i j
    simp only [reduced, kernel, Matrix.of_apply, mem_shape_origin, mem_enlarged]
    by_cases h1 : (i : ℕ) ^ 2 + (j : ℕ) ^ 2 ≤ R ^ 2
    · simp [h1]
    · by_cases h2 : (i : ℕ) = s + 1 ∧ (j : ℕ) = s + 1
      · rw [if_neg h1, if_pos (Or.inl h2), hu, hv, h2.1, h2.2]
        simp only [eval_sub, eval_C, eval_X]
        push_cast; ring
      · rw [if_neg h1, if_neg (by tauto)]
  rw [heq]
  have h1 := rank_le_kappa 1 (enlarged R s hs1) (C (2 * ((s : ℝ) + 1) ^ 2) - X)
    ((natDegree_sub_le _ _).trans (by rw [natDegree_C, natDegree_X]; norm_num))
    (fun i : Fin (numRows R 0 0) => algebraMap (centreField 0 0) ℝ (rowSq 0 0 i))
    (fun j : Fin (numCols R 0 0) => algebraMap (centreField 0 0) ℝ (colSq 0 0 j))
  have h2 := h1.1.trans h1.2
  have hR0 : (enlarged R s hs1).colLen 0 = R + 1 := by
    refine eq_of_forall_lt_iff fun i => ?_
    rw [← YoungDiagram.mem_iff_lt_colLen, mem_enlarged]
    constructor
    · rintro (h | h)
      · omega
      · have : i ≤ R := by nlinarith
        omega
    · intro h
      right
      have := Nat.pow_le_pow_left (show i ≤ R by omega) 2
      simpa using this
  have hC0 : (enlarged R s hs1).rowLen 0 = R + 1 := by
    refine eq_of_forall_lt_iff fun i => ?_
    rw [← YoungDiagram.mem_iff_lt_rowLen, mem_enlarged]
    constructor
    · rintro (h | h)
      · omega
      · have : i ≤ R := by nlinarith
        omega
    · intro h
      right
      have := Nat.pow_le_pow_left (show i ≤ R by omega) 2
      simpa using this
  have h3 := kappa_add_one_le (F := enlarged R s hs1) 2 (by omega)
  have h4 := Pmax_add_B (enlarged R s hs1)
  have h5 : (s + 1, s + 1) ∈ enlarged R s hs1 := mem_enlarged.2 (Or.inl ⟨rfl, rfl⟩)
  have h6 := YoungDiagram.mem_iff_lt_rowLen.1 h5
  have h7 := YoungDiagram.mem_iff_lt_colLen.1
    ((enlarged R s hs1).up_left_mem le_rfl (Nat.zero_le _) h5)
  have h8 := le_Pmax (F := enlarged R s hs1) (p := s + 2) (by omega) (by omega)
  have h9 : lam (enlarged R s hs1) (s + 2) = (enlarged R s hs1).rowLen (s + 1) := rfl
  rw [hR0, hC0] at h4
  have h10 : s + 1 ≤ R := by nlinarith
  exact_mod_cast h2.trans (show kappa 2 (enlarged R s hs1) ≤ 2 * R + 1 - (2 * s + 1) by omega)

/-- **Theorem `thm:radial-nongeneric`(a)(i), comparison with the generic rank `n`** of degree-`1`
fillings, over every extension of `ℚ`: there is no drop at `R = 1`, the generic rank exceeds `r` for
every qualifying `R ≥ 4`, it equals `r + 1 = N` at `R = 4`, and `r < r + 1 < N = R + 1` for `R ≥ 5`. -/
theorem linear_counterexample_generic {R : ℕ} (hR : 1 ≤ R)
    (hodd : Odd ⌊Real.sqrt 2 * (R : ℝ)⌋₊) (L : Type*) [Field L] [Algebra (centreField 0 0) L]
    (K : Type*) [Field K] {r : ℕ} (hr : (disk K R 0 0).eRank = r) :
    numRows R 0 0 = R + 1 ∧ numCols R 0 0 = R + 1 ∧
    ∃ n, IsGenericRank L 1 R 0 0 n ∧ (R = 1 ∨ 4 ≤ R) ∧ (R = 1 → n = r) ∧ (4 ≤ R → r < n) ∧
      (R = 4 → n = r + 1 ∧ n = R + 1) ∧ (5 ≤ R → n = r + 1 ∧ r + 1 < R + 1) := by
  have h0 : (0 : ℝ) ∈ uniformCoord := by simp [uniformCoord]
  have hN : numRows R 0 0 = R + 1 := numRows_origin R
  have hM : numCols R 0 0 = R + 1 := by rw [← numRows_swap]; exact numRows_origin R
  have hg := (uniform_generic h0 h0 (ρ := R) (by simp) 1 L K hr).2
  rw [hN, hM] at hg
  rw [eRank_disk_origin K hR] at hr
  have hr' : 2 * R + 1 - ⌊Real.sqrt 2 * (R : ℝ)⌋₊ = r := by exact_mod_cast hr
  rw [floor_spec] at hr' hodd
  refine ⟨hN, hM, _, hg, ?_⟩
  by_cases h5 : 5 ≤ R
  · have h6 : R + 2 ≤ Nat.sqrt (2 * R ^ 2) := Nat.le_sqrt'.2 (by nlinarith)
    omega
  · have h123 : R = 1 ∨ R = 2 ∨ R = 3 ∨ R = 4 := by omega
    rcases h123 with rfl | rfl | rfl | rfl
    · have : Nat.sqrt (2 * 1 ^ 2) = 1 := by decide +kernel
      omega
    · exact absurd hodd (by decide +kernel)
    · exact absurd hodd (by decide +kernel)
    · have : Nat.sqrt (2 * 4 ^ 2) = 5 := by decide +kernel
      omega

/-! ### The shape of `D_2(a, a)` for `a ∈ [1/4, 1/3]` -/

section FourByFour

variable {a : ℝ}

lemma quarter_third (ha : a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) :
    a ∈ Set.Icc (0 : ℝ) (1 / 2) ∧ foldedDist a 0 = a ∧ foldedDist a 1 = 1 - a ∧
      foldedDist a 2 = 1 + a ∧ foldedDist a 3 = 2 - a ∧ foldedDist a 4 = 2 + a := by
  have h : 0 < a ∧ a < 1 / 2 := by constructor <;> linarith [ha.1, ha.2]
  refine ⟨⟨h.1.le, h.2.le⟩, ?_⟩
  simp only [foldedDist_half h, sortedDist]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> norm_num
  all_goals ring

/-- The row lengths are `(4, 4, 3, 2)`. -/
theorem quarter_third_shape (ha : a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) :
    numRows 2 a a = 4 ∧ numCols 2 a a = 4 ∧ (shape 2 a a).rowLen 0 = 4 ∧
      (shape 2 a a).rowLen 1 = 4 ∧ (shape 2 a a).rowLen 2 = 3 ∧ (shape 2 a a).rowLen 3 = 2 := by
  obtain ⟨-, e0, e1, e2, e3, e4⟩ := quarter_third ha
  obtain ⟨h1, h2⟩ := ha
  have r0 : (shape 2 a a).rowLen 0 = 4 := by
    refine rowLen_eq (l := 3) ?_ ?_ <;> norm_num only [e0, e1, e2, e3, e4] <;> nlinarith
  have c0 : numRows 2 a a = 4 := by rw [numRows, colLen_shape]; exact r0
  refine ⟨c0, r0, r0, ?_, ?_, ?_⟩
  · refine rowLen_eq (l := 3) ?_ ?_ <;> norm_num only [e0, e1, e2, e3, e4] <;> nlinarith
  · refine rowLen_eq (l := 2) ?_ ?_ <;> norm_num only [e0, e1, e2, e3, e4] <;> nlinarith
  · refine rowLen_eq (l := 1) ?_ ?_ <;> norm_num only [e0, e1, e2, e3, e4] <;> nlinarith

lemma quarter_third_invariants (ha : a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) :
    numLengths (shape 2 a a) = 3 ∧ delta (shape 2 a a) = 0 := by
  obtain ⟨c0, -, r0, r1, r2, r3⟩ := quarter_third_shape ha
  have h : ∀ p ∈ Icc 1 4, lam (shape 2 a a) p = if p ≤ 2 then 4 else 6 - p := by
    intro p hp
    obtain ⟨hp1, hp2⟩ := mem_Icc.1 hp
    unfold lam
    interval_cases p <;> simp [*]
  have h1 : numLengths (shape 2 a a) = 3 := by rw [numLengths_of_table c0 _ h]; decide
  have h2 : Pmax (shape 2 a a) = 6 := by rw [Pmax_of_table c0 _ h]; decide
  have h3 : (shape 2 a a).colLen 0 = 4 := c0
  exact ⟨h1, by unfold delta B; rw [h1, h2, h3, r0]; rfl⟩

/-- `r = 3`, `δ = 0`, and the generic rank is `4` for every degree `m ≥ 1`. -/
theorem quarter_third_generic (ha : a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) (K : Type*) [Field K]
    {m : ℕ} (hm : 1 ≤ m) (L : Type*) [Field L] [Algebra (centreField a a) L] :
    (disk K 2 a a).eRank = 3 ∧ delta (shape 2 a a) = 0 ∧ kappa (m + 1) (shape 2 a a) = 4 ∧
      IsGenericRank L m 2 a a 4 := by
  obtain ⟨c0, d0, -⟩ := quarter_third_shape ha
  obtain ⟨h1, h2⟩ := quarter_third_invariants ha
  have ha' := (quarter_third ha).1
  have h3 := zero_surplus (hasSize_shape 2 a a) (by omega) h2 (d := m + 1) (by omega)
  have h4 : kappa (m + 1) (shape 2 a a) = 4 := by rw [h3.1, h3.2, c0, d0, h1]; omega
  refine ⟨by rw [eRank_disk_eq_numLengths K ha' ha', h1]; rfl, h2, h4, ?_⟩
  rw [← h4]
  exact isGenericRank_kappa L ha' ha' m 2

/-- `u_i = v_i` for `D_2(a, a)`. -/
def sqDist (a : ℝ) (i : Fin 4) : ℝ := ![a ^ 2, (1 - a) ^ 2, (1 + a) ^ 2, (2 - a) ^ 2] i

/-- The reduced matrix `Ã(φ)` of `D_2(a, a)`, written out with its row lengths `(4, 4, 3, 2)`. -/
noncomputable def fourMat (φ : ℝ[X]) (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => if (i : ℕ) + j ≤ 4 then φ.eval (sqDist a i + sqDist a j) else 0

/-- `fourMat` is the reduced matrix. -/
theorem reduced_eq_fourMat (ha : a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) (φ : ℝ[X]) :
    reduced ℝ φ 2 a a = (fourMat φ a).submatrix (Fin.cast (quarter_third_shape ha).1)
      (Fin.cast (quarter_third_shape ha).2.1) := by
  obtain ⟨c0, d0, r0, r1, r2, r3⟩ := quarter_third_shape ha
  obtain ⟨ha', e0, e1, e2, e3, -⟩ := quarter_third ha
  have hs : ∀ k : Fin 4, foldedDist a k ^ 2 = sqDist a k := by
    intro k; fin_cases k <;> simp [sqDist, e0, e1, e2, e3]
  have hm : ∀ i j : Fin 4, ((i : ℕ), (j : ℕ)) ∈ shape 2 a a ↔ (i : ℕ) + j ≤ 4 := by
    intro i j
    rw [YoungDiagram.mem_iff_lt_rowLen]
    have := j.2
    fin_cases i <;> simp [r0, r1, r2, r3] <;> omega
  ext i j
  have hu : algebraMap (centreField a a) ℝ (rowSq a a i) = sqDist a (Fin.cast c0 i) :=
    (coe_rowSq ha' i).trans (hs (Fin.cast c0 i))
  have hv : algebraMap (centreField a a) ℝ (colSq a a j) = sqDist a (Fin.cast d0 j) :=
    (coe_colSq ha' j).trans (hs (Fin.cast d0 j))
  have h1 := hm (Fin.cast c0 i) (Fin.cast d0 j)
  simp only [Fin.val_cast] at h1
  simp only [reduced, kernel, fourMat, Matrix.of_apply, Matrix.submatrix_apply, Fin.val_cast, h1,
    hu, hv]

theorem eRank_eq_fourMat (ha : a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) (φ : ℝ[X]) :
    (radial ℝ φ 2 a a).eRank = (fourMat φ a).rank := by
  obtain ⟨ha', -⟩ := quarter_third ha
  rw [eRank_radial ℝ ha' ha', reduced_eq_fourMat ha]
  exact congrArg _ (Matrix.rank_submatrix (fourMat φ a) (finCongr (quarter_third_shape ha).1)
    (finCongr (quarter_third_shape ha).2.1))

lemma rank_lt_of_det_eq_zero {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (h : A.det = 0) :
    A.rank < n := by
  refine lt_of_le_of_ne A.rank_le_width fun h1 => ?_
  have h2 : LinearMap.range A.mulVecLin = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]; exact h1
  have h3 : Function.Surjective A.mulVec := LinearMap.range_eq_top.1 h2
  have h4 := (Matrix.isUnit_iff_isUnit_det A).1 (Matrix.mulVec_surjective_iff_isUnit.1 h3)
  rw [h] at h4
  exact not_isUnit_zero h4

/-- When the determinant vanishes and `φ` has no zero on the disk, the rank is exactly `3`. -/
lemma eRank_eq_three (ha : a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3)) {φ : ℝ[X]}
    (hφ : ∀ t, 0 ≤ t → 0 < φ.eval t) (h : (fourMat φ a).det = 0) :
    (radial ℝ φ 2 a a).eRank = 3 := by
  classical
  have h1 := eRank_disk_le_radial (ρ := 2) (a := a) (b := a) ℝ ℝ (φ := φ) fun i j hij => by
    rw [radial_real_apply, if_pos hij]
    exact (hφ _ (by positivity)).ne'
  rw [(quarter_third_generic ha ℝ le_rfl ℝ).1, eRank_eq_fourMat ha] at h1
  have h2 := rank_lt_of_det_eq_zero h
  rw [eRank_eq_fourMat ha]
  have h3 : 3 ≤ (fourMat φ a).rank := by exact_mod_cast h1
  exact_mod_cast (show (fourMat φ a).rank = 3 by omega)

lemma det_four (a b c d e f g h i j k l m : ℝ) :
    (!![a, b, c, d; e, f, g, h; i, j, k, 0; l, m, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ).det =
      -l * (-(b * (h * k)) + c * (h * j) + d * (f * k - g * j)) +
        m * (-(a * (h * k)) + c * (h * i) + d * (e * k - g * i)) := by
  rw [Matrix.det_succ_row _ 3]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply]
  simp [Fin.succAbove, Fin.lt_def]
  ring

lemma det_fourMat (φ : ℝ[X]) (a : ℝ) : (fourMat φ a).det =
    (!![φ.eval (a ^ 2 + a ^ 2), φ.eval (a ^ 2 + (1 - a) ^ 2), φ.eval (a ^ 2 + (1 + a) ^ 2),
        φ.eval (a ^ 2 + (2 - a) ^ 2);
      φ.eval ((1 - a) ^ 2 + a ^ 2), φ.eval ((1 - a) ^ 2 + (1 - a) ^ 2),
        φ.eval ((1 - a) ^ 2 + (1 + a) ^ 2), φ.eval ((1 - a) ^ 2 + (2 - a) ^ 2);
      φ.eval ((1 + a) ^ 2 + a ^ 2), φ.eval ((1 + a) ^ 2 + (1 - a) ^ 2),
        φ.eval ((1 + a) ^ 2 + (1 + a) ^ 2), 0;
      φ.eval ((2 - a) ^ 2 + a ^ 2), φ.eval ((2 - a) ^ 2 + (1 - a) ^ 2), 0, 0] :
      Matrix (Fin 4) (Fin 4) ℝ).det := by
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [fourMat, sqDist]

/-! ### `thm:radial-nongeneric`(a)(ii) -/

/-- `φ(t) = 1 + 16 α₁ t + 256 t²`. -/
noncomputable def quadPoly (α₁ : ℝ) : ℝ[X] := C 1 + C (16 * α₁) * X + C 256 * X ^ 2

lemma eval_quadPoly (α₁ t : ℝ) : (quadPoly α₁).eval t = 1 + 16 * α₁ * t + 256 * t ^ 2 := by
  simp [quadPoly]

/-- **Theorem `thm:radial-nongeneric`(a)(ii).** On `D_2(1/4, 1/4)`, with `N = M = 4`, `r = 3` and
generic rank `4` for `m = 2`, the polynomial `1 + 16 α₁ t + 256 t²` has positive coefficients for
every `α₁ > 0`; the determinant of the reduced matrix has the stated values, and some
`α₁ ∈ (1, 10)` gives rank `3`. -/
theorem quadratic_counterexample (K : Type*) [Field K] (L : Type*) [Field L]
    [Algebra (centreField (1 / 4) (1 / 4)) L] :
    (numRows 2 (1 / 4) (1 / 4) = 4 ∧ numCols 2 (1 / 4) (1 / 4) = 4 ∧
      (disk K 2 (1 / 4) (1 / 4)).eRank = 3 ∧ IsGenericRank L 2 2 (1 / 4) (1 / 4) 4) ∧
    (∀ α₁, 0 < α₁ → (quadPoly α₁).natDegree = 2 ∧ ∀ k ≤ 2, 0 < (quadPoly α₁).coeff k) ∧
    (fourMat (quadPoly 1) (1 / 4)).det = -558907253056 ∧
    (fourMat (quadPoly 10) (1 / 4)).det = 99938374784 ∧
    ∃ α₁ ∈ Set.Ioo (1 : ℝ) 10, (fourMat (quadPoly α₁) (1 / 4)).det = 0 ∧
      (radial ℝ (quadPoly α₁) 2 (1 / 4) (1 / 4)).eRank = 3 := by
  have ha : (1 / 4 : ℝ) ∈ Set.Icc (1 / 4 : ℝ) (1 / 3) := ⟨le_rfl, by norm_num⟩
  obtain ⟨c0, d0, -⟩ := quarter_third_shape ha
  have hg := quarter_third_generic ha K (m := 2) (by norm_num) L
  have d1 : (fourMat (quadPoly 1) (1 / 4)).det = -558907253056 := by
    rw [det_fourMat]
    simp only [eval_quadPoly]
    rw [det_four]
    norm_num
  have d10 : (fourMat (quadPoly 10) (1 / 4)).det = 99938374784 := by
    rw [det_fourMat]
    simp only [eval_quadPoly]
    rw [det_four]
    norm_num
  refine ⟨⟨c0, d0, hg.1, hg.2.2.2⟩, fun α₁ hα => ⟨?_, ?_⟩, d1, d10, ?_⟩
  · unfold quadPoly
    compute_degree!
  · intro k hk
    unfold quadPoly
    interval_cases k <;> simp [coeff_X, coeff_one, hα, coeff_C]
  · have hc : Continuous fun α₁ => (fourMat (quadPoly α₁) (1 / 4)).det := by
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [fourMat, Matrix.of_apply, eval_quadPoly]
      split_ifs <;> fun_prop
    have h := intermediate_value_Ioo (show (1 : ℝ) ≤ 10 by norm_num) hc.continuousOn
    obtain ⟨α₁, h1, h2⟩ := h (show (0 : ℝ) ∈ _ by simp only [d1, d10]; constructor <;> norm_num)
    refine ⟨α₁, h1, h2, eRank_eq_three ha (fun t ht => ?_) h2⟩
    rw [eval_quadPoly]
    have := h1.1
    positivity

/-! ### `prop:cube-witness` -/

/-- `φ(t) = (1 + t)³`. -/
noncomputable def cubePoly : ℝ[X] := (1 + X) ^ 3

lemma eval_cubePoly (t : ℝ) : cubePoly.eval t = (1 + t) ^ 3 := by simp [cubePoly]

/-- **Proposition `prop:cube-witness`.** -/
theorem cube_witness (K : Type*) [Field K] :
    (∀ a ∈ Set.Icc (1 / 4 : ℝ) (1 / 3),
      (numRows 2 a a = 4 ∧ numCols 2 a a = 4 ∧
        (List.range 4).map (shape 2 a a).rowLen = [4, 4, 3, 2]) ∧
      (disk K 2 a a).eRank = 3 ∧ delta (shape 2 a a) = 0 ∧ kappa 4 (shape 2 a a) = 4 ∧
      IsGenericRank ℝ 3 2 a a 4) ∧
    4 ^ 24 * (fourMat cubePoly (1 / 4)).det = 3053609660711632896 ∧
    3 ^ 24 * (fourMat cubePoly (1 / 3)).det = -2198819347750800 ∧
    (cubePoly.natDegree = 3 ∧ (∀ k ≤ 3, 0 < cubePoly.coeff k) ∧ ∀ t, 0 ≤ t → 0 < cubePoly.eval t) ∧
    ∃ a ∈ Set.Ioo (1 / 4 : ℝ) (1 / 3), (radial ℝ cubePoly 2 a a).eRank = 3 := by
  have d1 : 4 ^ 24 * (fourMat cubePoly (1 / 4)).det = 3053609660711632896 := by
    rw [det_fourMat]
    simp only [eval_cubePoly]
    rw [det_four]
    norm_num
  have d2 : 3 ^ 24 * (fourMat cubePoly (1 / 3)).det = -2198819347750800 := by
    rw [det_fourMat]
    simp only [eval_cubePoly]
    rw [det_four]
    norm_num
  have hpos : ∀ t, 0 ≤ t → 0 < cubePoly.eval t := fun t ht => by
    rw [eval_cubePoly]; positivity
  refine ⟨fun a ha => ?_, d1, d2, ⟨?_, ?_, hpos⟩, ?_⟩
  · obtain ⟨c0, e0, r0, r1, r2, r3⟩ := quarter_third_shape ha
    have hg := quarter_third_generic ha K (m := 3) (by norm_num) ℝ
    exact ⟨⟨c0, e0, by simp [List.range_succ, *]⟩, hg.1, hg.2.1, hg.2.2.1, hg.2.2.2⟩
  · unfold cubePoly
    compute_degree!
  · intro k hk
    unfold cubePoly
    rw [add_comm, coeff_X_add_one_pow]
    exact_mod_cast Nat.choose_pos hk
  · have hc : Continuous fun a => (fourMat cubePoly a).det := by
      refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
      simp only [fourMat, Matrix.of_apply, eval_cubePoly]
      have hs : ∀ i, Continuous fun a => sqDist a i := by
        intro i
        fin_cases i <;> simp only [sqDist] <;> simp <;> fun_prop
      have h1 := hs i
      have h2 := hs j
      split_ifs <;> fun_prop
    have h := intermediate_value_Ioo' (show (1 / 4 : ℝ) ≤ 1 / 3 by norm_num) hc.continuousOn
    obtain ⟨a, h1, h2⟩ := h (show (0 : ℝ) ∈ Set.Ioo (fourMat cubePoly (1 / 3)).det
      (fourMat cubePoly (1 / 4)).det from ⟨by linarith, by linarith⟩)
    exact ⟨a, h1, eRank_eq_three ⟨h1.1.le, h1.2.le⟩ hpos h2⟩

end FourByFour

end LatticeDisk.Radial
