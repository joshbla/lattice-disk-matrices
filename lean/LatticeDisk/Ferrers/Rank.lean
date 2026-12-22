import LatticeDisk.Ferrers.Greedy
import LatticeDisk.Ferrers.SchoenbergWhitney

/-!
# Rank of Ferrers-truncated polynomial kernels

The upper bound by `κ`, and the generic lower bound in characteristic `0`.
-/

namespace LatticeDisk.Ferrers

open Finset Polynomial

variable {K : Type*} [Field K] {N M m : ℕ} {F : YoungDiagram}

/-- `A(φ) = (φ(u_i + v_j) 1_{(i,j) ∈ F})`. -/
def kernel (F : YoungDiagram) (φ : K[X]) (u : Fin N → K) (v : Fin M → K) :
    Matrix (Fin N) (Fin M) K :=
  Matrix.of fun i j => if ((i : ℕ), (j : ℕ)) ∈ F then φ.eval (u i + v j) else 0

/-- `H_φ`, with entries `α_{s+t} * binom (s+t) s` for `s + t ≤ m` and `0` otherwise. -/
def hankel (m : ℕ) (φ : K[X]) : Matrix (Fin (m + 1)) (Fin (m + 1)) K :=
  Matrix.of fun s t =>
    if (s : ℕ) + t ≤ m then φ.coeff (s + t) * (((s : ℕ) + t).choose s : K) else 0

/-! ### Upper bound -/

theorem matrix_rank_add_le (A B : Matrix (Fin N) (Fin M) K) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  refine (Submodule.finrank_mono ?_).trans (Submodule.finrank_add_le_finrank_add_finrank _ _)
  rintro _ ⟨x, rfl⟩
  exact Submodule.add_mem_sup ⟨x, rfl⟩ ⟨x, rfl⟩

/-- The matrix `g` restricted to the cells of `P`. -/
def restr (g : Fin N → Fin M → K) (P : Finset (ℕ × ℕ)) : Matrix (Fin N) (Fin M) K :=
  Matrix.of fun i j => if ((i : ℕ), (j : ℕ)) ∈ P then g i j else 0

theorem rank_restr_le_sum (g : Fin N → Fin M → K) (L : List (Finset (ℕ × ℕ))) :
    ∀ A : Finset (ℕ × ℕ), L.Pairwise Disjoint → (∀ c, c ∈ A ↔ ∃ P ∈ L, c ∈ P) →
      (restr g A).rank ≤ (L.map fun P => (restr g P).rank).sum := by
  induction L with
  | nil =>
    intro A _ hA
    have : restr g A = 0 := by
      ext i j
      exact if_neg fun h => by simpa using (hA _).1 h
    rw [this, Matrix.rank_zero]
    exact Nat.zero_le _
  | cons P L ih =>
    intro A hL hA
    rw [List.pairwise_cons] at hL
    have h1 := ih (A \ P) hL.2 (fun c => by
      rw [mem_sdiff, hA]
      constructor
      · rintro ⟨⟨Q, hQ, hc⟩, hcP⟩
        rcases List.mem_cons.1 hQ with rfl | hQ
        · exact absurd hc hcP
        · exact ⟨Q, hQ, hc⟩
      · rintro ⟨Q, hQ, hc⟩
        exact ⟨⟨Q, List.mem_cons_of_mem _ hQ, hc⟩,
          fun hcP => disjoint_left.1 (hL.1 Q hQ) hcP hc⟩)
    have h2 : restr g A = restr g P + restr g (A \ P) := by
      ext i j
      have hsub : ((i : ℕ), (j : ℕ)) ∈ P → ((i : ℕ), (j : ℕ)) ∈ A :=
        fun h => (hA _).2 ⟨P, by simp, h⟩
      by_cases h3 : ((i : ℕ), (j : ℕ)) ∈ P
      · simp [restr, h3, hsub h3]
      · simp [restr, h3]
    rw [h2, List.map_cons, List.sum_cons]
    exact (matrix_rank_add_le _ _).trans (Nat.add_le_add_left h1 _)

theorem eval_add_eq (φ : K[X]) (hφ : φ.natDegree ≤ m) (x y : K) :
    φ.eval (x + y) = ∑ s : Fin (m + 1), ∑ t : Fin (m + 1), x ^ (s : ℕ) * hankel m φ s t *
      y ^ (t : ℕ) := by
  let f : ℕ → ℕ → K := fun s t => φ.coeff (s + t) * ((s + t).choose s : K) * (x ^ s * y ^ t)
  have h1 : φ.eval (x + y) = ∑ s ∈ range (m + 1), ∑ t ∈ range (m + 1 - s), f s t := by
    rw [eval_eq_sum_range' (Nat.lt_succ_of_le hφ)]
    calc ∑ n ∈ range (m + 1), φ.coeff n * (x + y) ^ n
        = ∑ n ∈ range (m + 1), ∑ s ∈ range (n + 1), f s (n - s) := by
          refine sum_congr rfl fun n _ => ?_
          rw [add_pow, mul_sum]
          refine sum_congr rfl fun s hs => ?_
          have : s + (n - s) = n := by have := mem_range.1 hs; omega
          simp only [f, this]
          ring
      _ = ∑ s ∈ range (m + 1), ∑ n ∈ Ico s (m + 1), f s (n - s) := by
          refine sum_comm' fun n s => ?_
          simp only [mem_range, mem_Ico]
          omega
      _ = _ := by
          refine sum_congr rfl fun s _ => ?_
          rw [sum_Ico_eq_sum_range]
          exact sum_congr rfl fun t _ => by rw [Nat.add_sub_cancel_left]
  rw [h1, ← Fin.sum_univ_eq_sum_range (fun s => ∑ t ∈ range (m + 1 - s), f s t)]
  refine sum_congr rfl fun s _ => ?_
  let g : ℕ → K := fun t => x ^ (s : ℕ) *
    (if (s : ℕ) + t ≤ m then φ.coeff (s + t) * (((s : ℕ) + t).choose s : K) else 0) * y ^ t
  change _ = ∑ t : Fin (m + 1), g t
  rw [Fin.sum_univ_eq_sum_range g]
  have h2 : range (m + 1 - s) = (range (m + 1)).filter fun t => (s : ℕ) + t ≤ m := by
    ext t; simp; omega
  rw [h2, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  simp only [f, g]
  split_ifs
  · ring
  · ring

theorem rank_rect_le (φ : K[X]) (hφ : φ.natDegree ≤ m) (u : Fin N → K) (v : Fin M → K)
    (S T : Finset ℕ) :
    (restr (fun i j => φ.eval (u i + v j)) (S ×ˢ T)).rank ≤ (hankel m φ).rank := by
  have h : restr (fun i j => φ.eval (u i + v j)) (S ×ˢ T) =
      (Matrix.of fun (i : Fin N) (s : Fin (m + 1)) => if (i : ℕ) ∈ S then u i ^ (s : ℕ) else 0) *
        hankel m φ *
      (Matrix.of fun (t : Fin (m + 1)) (j : Fin M) => if (j : ℕ) ∈ T then v j ^ (t : ℕ) else 0) := by
    ext i j
    simp only [restr, Matrix.of_apply, Matrix.mul_apply, mem_product]
    by_cases h1 : (i : ℕ) ∈ S <;> by_cases h2 : (j : ℕ) ∈ T <;> simp only [h1, h2, and_self,
      and_false, false_and, if_true, if_false, zero_mul, mul_zero, sum_const_zero]
    rw [eval_add_eq φ hφ, sum_comm]
    exact sum_congr rfl fun t _ => by rw [sum_mul]
  rw [h]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem rank_row_le (g : Fin N → Fin M → K) {P : Finset (ℕ × ℕ)} (h : ∃ a, ∀ c ∈ P, c.1 = a) :
    (restr g P).rank ≤ 1 := by
  obtain ⟨a, ha⟩ := h
  by_cases haN : a < N
  · have : restr g P = Matrix.vecMulVec (fun i : Fin N => if (i : ℕ) = a then 1 else 0)
        (fun j => restr g P ⟨a, haN⟩ j) := by
      ext i j
      rw [Matrix.vecMulVec_apply]
      by_cases hi : (i : ℕ) = a
      · obtain rfl : i = ⟨a, haN⟩ := Fin.ext hi
        simp
      · rw [if_neg hi, zero_mul]
        exact if_neg fun hc => hi (ha _ hc)
    rw [this]
    exact Matrix.rank_vecMulVec_le _ _
  · have : restr g P = 0 := by
      ext i j
      exact if_neg fun hc => haN ((ha _ hc) ▸ i.2)
    rw [this, Matrix.rank_zero]
    exact Nat.zero_le _

theorem rank_col_le (g : Fin N → Fin M → K) {P : Finset (ℕ × ℕ)} (h : ∃ a, ∀ c ∈ P, c.2 = a) :
    (restr g P).rank ≤ 1 := by
  obtain ⟨a, ha⟩ := h
  by_cases haM : a < M
  · have : restr g P = Matrix.vecMulVec (fun i => restr g P i ⟨a, haM⟩)
        (fun j : Fin M => if (j : ℕ) = a then 1 else 0) := by
      ext i j
      rw [Matrix.vecMulVec_apply]
      by_cases hj : (j : ℕ) = a
      · obtain rfl : j = ⟨a, haM⟩ := Fin.ext hj
        simp
      · rw [if_neg hj, mul_zero]
        exact if_neg fun hc => hj (ha _ hc)
    rw [this]
    exact Matrix.rank_vecMulVec_le _ _
  · have : restr g P = 0 := by
      ext i j
      exact if_neg fun hc => haM ((ha _ hc) ▸ j.2)
    rw [this, Matrix.rank_zero]
    exact Nat.zero_le _

theorem rank_kernel_le (F : YoungDiagram) (φ : K[X]) (hφ : φ.natDegree ≤ m) (u : Fin N → K)
    (v : Fin M → K) : (kernel F φ u v).rank ≤ kappa (hankel m φ).rank F := by
  obtain ⟨Rs, Ls, Cs, h1, h2⟩ := exists_partition_eq_kappa (hankel m φ).rank F
  rw [← h2]
  let g : Fin N → Fin M → K := fun i j => φ.eval (u i + v j)
  have h3 := rank_restr_le_sum g (Rs ++ Ls ++ Cs) F.cells h1.disjoint fun c =>
    ⟨h1.cover c, fun ⟨P, hP, hc⟩ => h1.toIsCover.subset P hP hc⟩
  rw [List.map_append, List.map_append, List.sum_append, List.sum_append] at h3
  have hR := List.sum_le_card_nsmul (Rs.map fun P => (restr g P).rank) (hankel m φ).rank (by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    obtain ⟨-, S, T, rfl⟩ := h1.rect P hP
    exact rank_rect_le φ hφ u v S T)
  have hL := List.sum_le_card_nsmul (Ls.map fun P => (restr g P).rank) 1 (by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    exact rank_row_le g (h1.row P hP).2)
  have hC := List.sum_le_card_nsmul (Cs.map fun P => (restr g P).rank) 1 (by
    intro x hx
    obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hx
    exact rank_col_le g (h1.col P hP).2)
  simp only [List.length_map, smul_eq_mul, mul_one] at hR hL hC
  have h4 : kernel F φ u v = restr g F.cells := rfl
  rw [h4]
  unfold cost
  rw [mul_comm]
  omega

/-! ### The greedy minor -/

theorem greedy_row_lt (hF : HasSize F N M) (t : Fin (kappa (m + 1) F)) :
    (greedy m F (t + 1)).1 - 1 < N := by
  have h := greedy_bounds ((greedy_snd_pos_iff (m := m) (F := F) (t + 1)).2 t.2)
  have := hF.rows
  omega

theorem greedy_col_lt (hF : HasSize F N M) (t : Fin (kappa (m + 1) F)) :
    (greedy m F (t + 1)).2 - 1 < M := by
  have h0 := (greedy_snd_pos_iff (m := m) (F := F) (t + 1)).2 t.2
  have h := greedy_bounds h0
  have h1 := lam_le F (greedy m F (t + 1)).1
  have := hF.cols
  omega

/-- `I = (i_1 < ⋯ < i_k)`, the rows of the greedy minor. -/
noncomputable def greedyRow (m : ℕ) (hF : HasSize F N M) (t : Fin (kappa (m + 1) F)) : Fin N :=
  ⟨(greedy m F (t + 1)).1 - 1, greedy_row_lt hF t⟩

/-- `J = (γ_k < ⋯ < γ_1)`, the columns of the greedy minor in increasing order. -/
noncomputable def greedyCol (m : ℕ) (hF : HasSize F N M) (t : Fin (kappa (m + 1) F)) : Fin M :=
  ⟨(greedy m F (t.rev + 1)).2 - 1, greedy_col_lt hF t.rev⟩

/-- The minor of any packing is nonsingular for the filling `(T + ε - t)^m`. -/
theorem det_packing_ne_zero {k : ℕ} {u : Fin N → ℝ} {v : Fin M → ℝ} (hu : StrictMono u)
    (hv : StrictMono v) {T ε : ℝ} (hT : ∀ (i : Fin N) (j : Fin M), ((i : ℕ), (j : ℕ)) ∈ F ↔ u i + v j ≤ T)
    (hε : 0 < ε) (hε' : ∀ i j, T < u i + v j → ε < u i + v j - T) {I : Fin k → Fin N}
    {J : Fin k → Fin M} (hp : IsPacking (m + 1) F k (fun t => I t) (fun t => J t.rev)) :
    ((kernel F ((C (T + ε) - X) ^ m) u v).submatrix I J).det ≠ 0 := by
  have hI : StrictMono I := hp.strictMono
  have hJ : StrictMono J := by
    intro a b hab
    have := hp.strictAnti (Fin.rev_lt_rev.2 hab)
    simpa using this
  have hcell : ∀ i j, u i + v j < T + ε ↔ ((i : ℕ), (j : ℕ)) ∈ F := by
    intro i j
    rw [hT]
    constructor
    · intro h
      by_contra hc
      have := hε' i j (not_le.1 hc)
      linarith
    · intro h; linarith
  have hM : (kernel F ((C (T + ε) - X) ^ m) u v).submatrix I J =
      (Matrix.of fun s j => tpow m ((T + ε - u (I s.rev)) - v (J j))).submatrix Fin.revPerm id := by
    ext t j
    simp only [Matrix.submatrix_apply, kernel, Matrix.of_apply, Fin.revPerm_apply, Fin.rev_rev,
      id_eq, eval_pow, eval_sub, eval_C, eval_X]
    unfold tpow
    by_cases h : ((I t : ℕ), (J j : ℕ)) ∈ F
    · have := (hcell _ _).2 h
      rw [if_pos h, if_pos (by linarith), sub_sub]
    · have := mt (hcell _ _).1 h
      rw [if_neg h, if_neg (by linarith)]
  rw [hM, Matrix.det_permute]
  refine mul_ne_zero ?_ (det_tpow_ne_zero m k _ _ ?_ ?_ ?_ ?_)
  · exact Int.cast_ne_zero.2 (Units.ne_zero _)
  · exact hv.comp hJ
  · intro a b hab
    have := hu (hI (Fin.rev_lt_rev.2 hab))
    simp only
    linarith
  · intro s
    have h := hp.mem s.rev
    simp only [Fin.rev_rev] at h
    have := (hcell _ _).2 h
    linarith
  · intro s t hst
    have h := hp.notMem t.rev s.rev (by simp only [Fin.val_rev]; omega)
    simp only [Fin.rev_rev] at h
    have h1 : T < u (I s.rev) + v (J t) := by
      by_contra hc
      exact h ((hT _ _).2 (not_lt.1 hc))
    have := hε' _ _ h1
    linarith

theorem greedy_minor_isPacking (hF : HasSize F N M) :
    IsPacking (m + 1) F (kappa (m + 1) F) (fun t => greedyRow m hF t)
      (fun t => greedyCol m hF t.rev) := by
  have := greedy_isPacking ((greedy_snd_pos_iff (m := m) (F := F) _).2 le_rfl)
  simpa only [greedyRow, greedyCol, Fin.rev_rev] using this

/-! ### Generic coefficients -/

/-- The polynomial `α_0 + α_1 t + ⋯ + α_m t^m`. -/
noncomputable def polyOf (α : Fin (m + 1) → K) : K[X] := ∑ k, C (α k) * X ^ (k : ℕ)

theorem eval_polyOf (α : Fin (m + 1) → K) (x : K) :
    (polyOf α).eval x = ∑ k, α k * x ^ (k : ℕ) := by
  simp [polyOf, eval_finsetSum]

theorem natDegree_polyOf_le (α : Fin (m + 1) → K) : (polyOf α).natDegree ≤ m :=
  natDegree_sum_le_of_forall_le _ _ fun k _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (Nat.lt_succ_iff.1 k.2)

theorem polyOf_coeff (φ : K[X]) (hφ : φ.natDegree ≤ m) :
    polyOf (fun k : Fin (m + 1) => φ.coeff k) = φ := by
  unfold polyOf
  rw [Fin.sum_univ_eq_sum_range (fun k => C (φ.coeff k) * X ^ k)]
  exact (as_sum_range_C_mul_X_pow' φ (Nat.lt_succ_of_le hφ)).symm

/-- `φ(x)` as a polynomial in the coefficients of `φ`. -/
noncomputable def genEval (m : ℕ) (x : K) : MvPolynomial (Fin (m + 1)) K :=
  ∑ k : Fin (m + 1), MvPolynomial.X k * MvPolynomial.C (x ^ (k : ℕ))

theorem eval_genEval (x : K) (α : Fin (m + 1) → K) :
    MvPolynomial.eval α (genEval m x) = (polyOf α).eval x := by
  simp [genEval, eval_polyOf]

theorem genEval_ne_zero (x : K) : genEval m x ≠ 0 := by
  intro h
  have h1 := eval_genEval x (Pi.single 0 1 : Fin (m + 1) → K)
  rw [h, map_zero, eval_polyOf, sum_eq_single 0] at h1
  · simp at h1
  · intro b _ hb; simp [hb]
  · simp

/-- A minor of `A(φ)` as a polynomial in the coefficients of `φ`. -/
noncomputable def genMinor (m : ℕ) (F : YoungDiagram) (u : Fin N → K) (v : Fin M → K) {k : ℕ}
    (I : Fin k → Fin N) (J : Fin k → Fin M) : MvPolynomial (Fin (m + 1)) K :=
  (Matrix.of fun s t => if ((I s : ℕ), (J t : ℕ)) ∈ F then genEval m (u (I s) + v (J t))
    else 0).det

theorem eval_genMinor (u : Fin N → K) (v : Fin M → K) {k : ℕ} (I : Fin k → Fin N)
    (J : Fin k → Fin M) (α : Fin (m + 1) → K) :
    MvPolynomial.eval α (genMinor m F u v I J) =
      ((kernel F (polyOf α) u v).submatrix I J).det := by
  rw [genMinor, RingHom.map_det]
  congr 1
  ext s t
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.submatrix_apply,
    kernel]
  split_ifs
  · exact eval_genEval _ _
  · exact map_zero _

theorem map_genMinor {L : Type*} [Field L] (f : K →+* L) (u : Fin N → K) (v : Fin M → K) {k : ℕ}
    (I : Fin k → Fin N) (J : Fin k → Fin M) :
    MvPolynomial.map f (genMinor m F u v I J) =
      genMinor m F (fun i => f (u i)) (fun j => f (v j)) I J := by
  rw [genMinor, RingHom.map_det]
  unfold genMinor
  congr 1
  ext1 s t
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
  split_ifs
  · simp [genEval]
  · exact map_zero _

theorem genMinor_ne_zero_iff {L : Type*} [Field L] (f : K →+* L) (u : Fin N → K) (v : Fin M → K)
    {k : ℕ} (I : Fin k → Fin N) (J : Fin k → Fin M) :
    genMinor m F (fun i => f (u i)) (fun j => f (v j)) I J ≠ 0 ↔ genMinor m F u v I J ≠ 0 := by
  rw [← map_genMinor, Ne, Ne, map_eq_zero_iff _ (MvPolynomial.map_injective _ f.injective)]

end LatticeDisk.Ferrers
