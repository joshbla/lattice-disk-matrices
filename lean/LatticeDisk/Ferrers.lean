import LatticeDisk.Ferrers.Surplus
import LatticeDisk.Ferrers.Rank

/-!
# Ferrers duality: the statements of the paper

Theorem `thm:ferrers-duality` is `strong_duality` and `greedy_attains` for (a), `rank_le_kappa`
for (b), `greedy_minor_det_ne_zero` and `generic_rank` for (c). Proposition `prop:zero-surplus` is
`zero_surplus`, and the identity `eq:surplus-id` is `surplus_identity`.
-/

namespace LatticeDisk.Ferrers

open Finset Polynomial

variable {N M : ℕ} {F : YoungDiagram}

/-- **Theorem `thm:ferrers-duality`(a), min-max part.** `μ_d = κ_d = C_d(0, M)`, and `κ_d` is
unchanged when partitions are relaxed to covers. -/
theorem strong_duality (d : ℕ) (hF : HasSize F N M) :
    mu d F = kappa d F ∧ kappa d F = Cd d F 0 M ∧ kappaCover d F = kappa d F := by
  rw [← hF.cols, mu_eq_C, kappa_eq_C, kappaCover_eq_C]
  exact ⟨rfl, rfl, rfl⟩

/-- **Theorem `thm:ferrers-duality`(a), greedy part**, with `d = m + 1` and
`(i_t, γ_t) = greedy m F t`. The recurrence gives valid pairs exactly for `1 ≤ t ≤ κ_d`, stops at
the next step, its pairs form a packing (written with indices from `0`), and one pass over the `N`
rows computes it. -/
theorem greedy_attains (m : ℕ) (hF : HasSize F N M) :
    (∀ t, 1 ≤ t → t ≤ kappa (m + 1) F →
      1 ≤ (greedy m F t).1 ∧ (greedy m F t).1 ≤ N ∧ 1 ≤ (greedy m F t).2 ∧
        (greedy m F t).2 ≤ M) ∧
    (greedy m F (kappa (m + 1) F + 1)).2 = 0 ∧
    IsPacking (m + 1) F (kappa (m + 1) F) (fun t => (greedy m F (t + 1)).1 - 1)
      (fun t => (greedy m F (t + 1)).2 - 1) ∧
    scan m F N = (List.range' 1 (kappa (m + 1) F)).reverse.map (greedy m F) := by
  refine ⟨fun t h1 h2 => ?_, ?_, greedy_isPacking ((greedy_snd_pos_iff _).2 le_rfl),
    hF.rows ▸ scan_eq_greedy m F⟩
  · obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' h1
    have h3 := (greedy_snd_pos_iff (m := m) (F := F) _).2 h2
    have h4 := greedy_bounds h3
    have h5 := lam_le F (greedy m F (t + 1)).1
    have h6 := hF.rows
    have h7 := hF.cols
    omega
  · have := greedy_snd_pos_iff (m := m) (F := F) (kappa (m + 1) F + 1)
    omega

/-- **Theorem `thm:ferrers-duality`(b).** Over any field, with `d' = rank H_φ`. -/
theorem rank_le_kappa {K : Type*} [Field K] (m : ℕ) (F : YoungDiagram) (φ : K[X])
    (hφ : φ.natDegree ≤ m) (u : Fin N → K) (v : Fin M → K) :
    (kernel F φ u v).rank ≤ kappa (hankel m φ).rank F ∧
      kappa (hankel m φ).rank F ≤ kappa (m + 1) F :=
  ⟨rank_kernel_le F φ hφ u v, kappa_mono F (Matrix.rank_le_width _)⟩

/-- `ε_0 = min {u_i + v_j - T : u_i + v_j > T}`, which is `⊤` when there is no such pair. -/
noncomputable def eps0 (u : Fin N → ℝ) (v : Fin M → ℝ) (T : ℝ) : WithTop ℝ :=
  ((univ : Finset (Fin N × Fin M)).filter fun p => T < u p.1 + v p.2).inf
    fun p => ((u p.1 + v p.2 - T : ℝ) : WithTop ℝ)

theorem lt_eps0 {u : Fin N → ℝ} {v : Fin M → ℝ} {T ε : ℝ} (h : (ε : WithTop ℝ) < eps0 u v T) :
    ∀ i j, T < u i + v j → ε < u i + v j - T := fun i j hij =>
  WithTop.coe_lt_coe.1 (h.trans_le (Finset.inf_le (f := fun p : Fin N × Fin M =>
    ((u p.1 + v p.2 - T : ℝ) : WithTop ℝ)) (b := (i, j)) (by simpa using hij)))

theorem eps0_pos (u : Fin N → ℝ) (v : Fin M → ℝ) (T : ℝ) : 0 < eps0 u v T := by
  unfold eps0
  rw [Finset.lt_inf_iff (WithTop.coe_lt_top _)]
  intro p hp
  exact WithTop.coe_lt_coe.2 (sub_pos.2 (mem_filter.1 hp).2)

/-- **Theorem `thm:ferrers-duality`(c), explicit filling.** For `0 < ε < ε_0` the polynomial
`(T + ε - t)^m` has degree `m`, is positive on `F`, and its greedy minor of size `κ_{m+1}(F)` is
nonsingular. -/
theorem greedy_minor_det_ne_zero (m : ℕ) (hF : HasSize F N M) {u : Fin N → ℝ} {v : Fin M → ℝ}
    (hu : StrictMono u) (hv : StrictMono v) {T : ℝ}
    (hT : ∀ (i : Fin N) (j : Fin M), ((i : ℕ), (j : ℕ)) ∈ F ↔ u i + v j ≤ T) {ε : ℝ}
    (hε : 0 < ε) (hε' : (ε : WithTop ℝ) < eps0 u v T) :
    ((C (T + ε) - X) ^ m : ℝ[X]).natDegree = m ∧
    (∀ (i : Fin N) (j : Fin M), ((i : ℕ), (j : ℕ)) ∈ F →
      0 < ((C (T + ε) - X) ^ m : ℝ[X]).eval (u i + v j)) ∧
    ((kernel F ((C (T + ε) - X) ^ m) u v).submatrix (greedyRow m hF) (greedyCol m hF)).det ≠ 0 := by
  refine ⟨?_, fun i j hij => ?_,
    det_packing_ne_zero hu hv hT hε (lt_eps0 hε') (greedy_minor_isPacking hF)⟩
  · rw [natDegree_pow, natDegree_sub, natDegree_X_sub_C, mul_one]
  · have := (hT i j).1 hij
    simp only [eval_pow, eval_sub, eval_C, eval_X]
    exact pow_pos (by linarith) m

/-- `generic_rank` over the extensions of any subfield `K` of `ℝ` containing all `u_i` and `v_j`.
For a disk centred at `(a, b)` this applies with `K = ℚ(a, b)`. -/
theorem generic_rank_of_mem (m : ℕ) (hF : HasSize F N M) {u : Fin N → ℝ} {v : Fin M → ℝ}
    (hu : StrictMono u) (hv : StrictMono v) {T : ℝ}
    (hT : ∀ (i : Fin N) (j : Fin M), ((i : ℕ), (j : ℕ)) ∈ F ↔ u i + v j ≤ T)
    {K : IntermediateField ℚ ℝ}
    {uK : Fin N → K} {vK : Fin M → K} (huK : ∀ i, (uK i : ℝ) = u i) (hvK : ∀ j, (vK j : ℝ) = v j)
    (L : Type*) [Field L] [Algebra K L] :
    ∃ G : MvPolynomial (Fin (m + 1)) L, G ≠ 0 ∧ (∃ α, MvPolynomial.eval α G ≠ 0) ∧
      ∀ α : Fin (m + 1) → L, MvPolynomial.eval α G ≠ 0 →
        (kernel F (polyOf α) (fun i => algebraMap K L (uK i))
          (fun j => algebraMap K L (vK j))).rank = kappa (m + 1) F ∧
        α (Fin.last m) ≠ 0 ∧
        ∀ (i : Fin N) (j : Fin M), ((i : ℕ), (j : ℕ)) ∈ F →
          (polyOf α).eval (algebraMap K L (uK i) + algebraMap K L (vK j)) ≠ 0 := by
  obtain ⟨ε, hε, hε'⟩ : ∃ ε : ℝ, 0 < ε ∧ (ε : WithTop ℝ) < eps0 u v T := by
    rcases h : eps0 u v T with _ | e
    · exact ⟨1, one_pos, WithTop.coe_lt_top _⟩
    · have h0 := eps0_pos u v T
      rw [h] at h0
      have h1 : 0 < e := WithTop.coe_lt_coe.1 h0
      exact ⟨e / 2, by positivity, WithTop.coe_lt_coe.2 (by linarith)⟩
  obtain ⟨hdeg, -, hdet⟩ := greedy_minor_det_ne_zero m hF hu hv hT hε hε'
  set I := greedyRow m hF
  set J := greedyCol m hF
  have hR : genMinor m F u v I J ≠ 0 := by
    intro h
    apply hdet
    rw [← polyOf_coeff _ hdeg.le, ← eval_genMinor, h, map_zero]
  have hKne : genMinor m F uK vK I J ≠ 0 := by
    rw [← genMinor_ne_zero_iff (algebraMap K ℝ)]
    convert hR using 2
    · exact funext huK
    · exact funext hvK
  set uL := fun i => algebraMap K L (uK i)
  set vL := fun j => algebraMap K L (vK j)
  have hL : genMinor m F uL vL I J ≠ 0 := (genMinor_ne_zero_iff (algebraMap K L) uK vK I J).2 hKne
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Infinite L := Infinite.of_injective ((↑) : ℕ → L) Nat.cast_injective
  let P : MvPolynomial (Fin (m + 1)) L := ∏ p ∈ (univ : Finset (Fin N × Fin M)).filter
    (fun p => ((p.1 : ℕ), (p.2 : ℕ)) ∈ F), genEval m (uL p.1 + vL p.2)
  have hG : MvPolynomial.X (Fin.last m) * P * genMinor m F uL vL I J ≠ 0 :=
    mul_ne_zero (mul_ne_zero (MvPolynomial.X_ne_zero _)
      (prod_ne_zero_iff.2 fun p _ => genEval_ne_zero _)) hL
  refine ⟨_, hG, ?_, fun α hα => ?_⟩
  · by_contra! hcon
    exact hG (MvPolynomial.funext fun α => by rw [hcon α, map_zero])
  · rw [map_mul, map_mul, MvPolynomial.eval_X, eval_genMinor, map_prod] at hα
    have h1 := right_ne_zero_of_mul hα
    have h2 := left_ne_zero_of_mul hα
    refine ⟨le_antisymm ?_ ?_, left_ne_zero_of_mul h2, fun i j hij => ?_⟩
    · exact (rank_kernel_le F _ (natDegree_polyOf_le α) uL vL).trans
        (kappa_mono F (Matrix.rank_le_width _))
    · have h3 := Matrix.rank_of_det_ne_zero h1
      rw [Fintype.card_fin] at h3
      exact h3.ge.trans (Matrix.rank_submatrix_le _ _ _)
    · have h3 := prod_ne_zero_iff.1 (right_ne_zero_of_mul h2) (i, j) (by simpa using hij)
      rwa [eval_genEval] at h3

/-- The field `K = ℚ(u_1, …, u_N, v_1, …, v_M) ⊆ ℝ`. -/
noncomputable def coeffField (u : Fin N → ℝ) (v : Fin M → ℝ) : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ (Set.range u ∪ Set.range v)

/-- `u_i` as an element of `ℚ(u, v)`. -/
noncomputable def rowElt (u : Fin N → ℝ) (v : Fin M → ℝ) (i : Fin N) : coeffField u v :=
  ⟨u i, IntermediateField.subset_adjoin _ _ (Or.inl ⟨i, rfl⟩)⟩

/-- `v_j` as an element of `ℚ(u, v)`. -/
noncomputable def colElt (u : Fin N → ℝ) (v : Fin M → ℝ) (j : Fin M) : coeffField u v :=
  ⟨v j, IntermediateField.subset_adjoin _ _ (Or.inr ⟨j, rfl⟩)⟩

/-- **Theorem `thm:ferrers-duality`(c), generic rank.** Over every extension `L` of
`K = ℚ(u, v)`, there is a nonzero polynomial `G` in the coefficients `α_0, …, α_m` whose
nonvanishing locus (a nonempty Zariski-open set) consists of nonvanishing degree-`m` fillings of
rank `κ_{m+1}(F)`. -/
theorem generic_rank (m : ℕ) (hF : HasSize F N M) {u : Fin N → ℝ} {v : Fin M → ℝ}
    (hu : StrictMono u) (hv : StrictMono v) {T : ℝ}
    (hT : ∀ (i : Fin N) (j : Fin M), ((i : ℕ), (j : ℕ)) ∈ F ↔ u i + v j ≤ T)
    (L : Type*) [Field L] [Algebra (coeffField u v) L] :
    ∃ G : MvPolynomial (Fin (m + 1)) L, G ≠ 0 ∧ (∃ α, MvPolynomial.eval α G ≠ 0) ∧
      ∀ α : Fin (m + 1) → L, MvPolynomial.eval α G ≠ 0 →
        (kernel F (polyOf α) (fun i => algebraMap (coeffField u v) L (rowElt u v i))
          (fun j => algebraMap (coeffField u v) L (colElt u v j))).rank = kappa (m + 1) F ∧
        α (Fin.last m) ≠ 0 ∧
        ∀ (i : Fin N) (j : Fin M), ((i : ℕ), (j : ℕ)) ∈ F →
          (polyOf α).eval (algebraMap (coeffField u v) L (rowElt u v i) +
            algebraMap (coeffField u v) L (colElt u v j)) ≠ 0 :=
  generic_rank_of_mem m hF hu hv hT (fun _ => rfl) (fun _ => rfl) L

/-- **The surplus identity `eq:surplus-id`**, with its nonnegativity and vanishing criterion. Here
`surplusSum F p = ∑_{q<p} max (Δ_q - 1) 0 + ∑_{p≤q<N} 1{Δ_q = 0}`. -/
theorem surplus_identity (hF : HasSize F N M) (hN : 0 < N) :
    delta F = ((Icc 1 N).inf' ⟨1, mem_Icc.2 ⟨le_rfl, hN⟩⟩ (surplusSum F) : ℕ) ∧ 0 ≤ delta F ∧
      (delta F = 0 ↔
        ¬ ∃ p₁ p₂, 1 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < N ∧ 2 ≤ drop F p₁ ∧ drop F p₂ = 0) := by
  obtain ⟨rfl, -⟩ := hF
  exact ⟨delta_eq_inf hN, delta_nonneg hN, delta_eq_zero_iff hN⟩

/-- **Proposition `prop:zero-surplus`.** -/
theorem zero_surplus (hF : HasSize F N M) (hN : 0 < N) (hδ : delta F = 0) {d : ℕ} (hd : 1 ≤ d) :
    kappa d F = mu d F ∧ mu d F = min N (min M (numLengths F + d - 1)) := by
  obtain ⟨rfl, rfl⟩ := hF
  rw [mu_eq_C, ← kappa_eq_C]
  exact ⟨rfl, kappa_eq_of_delta_eq_zero hN hδ hd⟩

end LatticeDisk.Ferrers
