import LatticeDisk.Claims.IntervalRank

/-!
# The centred 4-boundary has the rank of the disk, plus one at the Pell radii (`prop:outline-indicator`(b))

Over every field and at every integer radius `R ≥ 1`, the indicator rank of centred `inner4` is
`rank D_R(0, 0)`, plus one exactly when `R² = 2s² + 1` for some `s ≥ 1`. For `R ≤ 120` the
exceptions are `R = 3, 17, 99`.
-/

open Matrix
open Module (finrank)

namespace LatticeDisk

variable {R : ℕ}

lemma mem_centred {i j : ℤ} : (i, j) ∈ support (R : ℝ) 0 0 ↔ i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 := by
  simp only [support, Set.mem_ofPred_eq, sub_zero]
  exact_mod_cast Iff.rfl

lemma mem_centred_inner4 {i j : ℤ} : (i, j) ∈ inner4 (support (R : ℝ) 0 0) ↔
    i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 ∧
      ((R : ℤ) ^ 2 < (|i| + 1) ^ 2 + j ^ 2 ∨ (R : ℤ) ^ 2 < i ^ 2 + (|j| + 1) ^ 2) := by
  rw [mem_inner4_iff]
  simp only [sub_zero, sq_abs]
  exact_mod_cast Iff.rfl

variable (F : Type*) [Field F]

/-- Column `j` of the centred disk. -/
noncomputable def dcol (R : ℕ) (j : ℤ) : ℤ → F := (disk F R 0 0).col j

/-- Column `j` of the centred 4-boundary. -/
noncomputable def ocol (R : ℕ) (j : ℤ) : ℤ → F := (indicator F (inner4 (support R 0 0))).col j

/-- The indicator of `|i| = s`. -/
def pair (s : ℤ) : ℤ → F := fun i => if |i| = s then 1 else 0

lemma dcol_apply (i j : ℤ) : dcol F R j i = if i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 then 1 else 0 := by
  classical
  simp only [dcol, Matrix.col, Matrix.transpose_apply, disk, mem_centred]

lemma ocol_apply (i j : ℤ) : ocol F R j i = if i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 ∧
    ((R : ℤ) ^ 2 < (|i| + 1) ^ 2 + j ^ 2 ∨ (R : ℤ) ^ 2 < i ^ 2 + (|j| + 1) ^ 2) then 1 else 0 := by
  classical
  simp only [ocol, Matrix.col, Matrix.transpose_apply, indicator, mem_centred_inner4]

lemma dcol_abs (j : ℤ) : dcol F R |j| = dcol F R j := by
  ext i; simp only [dcol_apply, sq_abs]

lemma ocol_abs (j : ℤ) : ocol F R |j| = ocol F R j := by
  ext i; simp only [ocol_apply, sq_abs, abs_abs]

/-- A column that is not repeated: the outline column is a difference of disk columns. -/
lemma ocol_of_normal {j : ℤ} (hj : 0 ≤ j)
    (h : ∀ i, 0 ≤ i → i ^ 2 + (j + 1) ^ 2 ≤ (R : ℤ) ^ 2 → (i + 1) ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2) :
    ocol F R j = dcol F R j - dcol F R (j + 1) := by
  ext i
  have h1 := h |i| (abs_nonneg i)
  rw [sq_abs] at h1
  simp only [Pi.sub_apply, ocol_apply, dcol_apply, abs_of_nonneg hj]
  by_cases h2 : i ^ 2 + (j + 1) ^ 2 ≤ (R : ℤ) ^ 2
  · have h3 : i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith
    rw [if_neg, if_pos h3, if_pos h2, sub_self]
    rintro ⟨-, h4 | h4⟩
    · exact absurd (h1 h2) (not_le.2 h4)
    · exact absurd h2 (not_le.2 h4)
  · rw [if_neg h2, sub_zero]
    simp only [not_le.1 h2, or_true, and_true]

/-- A repeated column: the outline column is a pair of tips. -/
lemma ocol_of_repeat {i₀ j : ℤ} (hi : 0 ≤ i₀) (hj : 0 ≤ j)
    (h1 : i₀ ^ 2 + (j + 1) ^ 2 ≤ (R : ℤ) ^ 2) (h2 : (R : ℤ) ^ 2 < (i₀ + 1) ^ 2 + j ^ 2) :
    ocol F R j = pair F i₀ ∧ dcol F R j = dcol F R (j + 1) := by
  constructor
  · ext i
    simp only [ocol_apply, pair, abs_of_nonneg hj]
    have e := abs_nonneg i
    have e2 := sq_abs i
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro ⟨h3, h4⟩
      have h5 : |i| ≤ i₀ := by by_contra! h; nlinarith
      by_contra h6
      have h7 : |i| + 1 ≤ i₀ := by omega
      rcases h4 with h4 | h4 <;> nlinarith
    · intro h
      rw [← e2, h]
      exact ⟨by nlinarith, Or.inl h2⟩
  · ext i
    simp only [dcol_apply]
    have e := abs_nonneg i
    have e2 := sq_abs i
    refine if_congr ⟨fun h3 => ?_, fun h3 => by nlinarith⟩ rfl rfl
    have h5 : |i| ≤ i₀ := by by_contra! h; nlinarith
    nlinarith

lemma pair_eq_sub {i₀ j j' : ℤ} (hi : 1 ≤ i₀) (hj : 0 ≤ j) (hjj : j ≤ j')
    (h2 : (R : ℤ) ^ 2 < (i₀ + 1) ^ 2 + j ^ 2) (h3 : i₀ ^ 2 + j' ^ 2 ≤ (R : ℤ) ^ 2)
    (h4 : (R : ℤ) ^ 2 < i₀ ^ 2 + (j' + 1) ^ 2) (h5 : (i₀ - 1) ^ 2 + (j' + 1) ^ 2 ≤ (R : ℤ) ^ 2) :
    pair F i₀ = dcol F R j' - dcol F R (j' + 1) := by
  ext i
  have e := abs_nonneg i
  have e2 := sq_abs i
  simp only [Pi.sub_apply, dcol_apply, pair]
  rcases lt_trichotomy |i| i₀ with h | h | h
  · have h6 : |i| ≤ i₀ - 1 := by omega
    have h7 : i ^ 2 + (j' + 1) ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith
    rw [if_neg h.ne, if_pos h7, if_pos (by nlinarith), sub_self]
  · rw [if_pos h, if_pos (by rw [← e2, h]; exact h3), if_neg (by rw [← e2, h]; exact not_le.2 h4),
      sub_zero]
  · have h6 : ¬ i ^ 2 + j' ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith
    rw [if_neg h.ne', if_neg h6, if_neg (by nlinarith), sub_self]

lemma not_two_sq (hR : 1 ≤ R) (s : ℤ) : (R : ℤ) ^ 2 ≠ 2 * s ^ 2 := by
  intro h
  have h1 : Irrational (Real.sqrt 2) := irrational_sqrt_two
  have hs : (s : ℝ) ≠ 0 := by
    rintro h0
    have : s = 0 := by exact_mod_cast h0
    subst this
    have : (1 : ℤ) ≤ R := by exact_mod_cast hR
    nlinarith
  refine h1 ⟨(R : ℚ) / |(s : ℚ)|, ?_⟩
  have h2 : (R : ℝ) ^ 2 = 2 * (s : ℝ) ^ 2 := by exact_mod_cast h
  push_cast
  symm
  rw [Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  rw [div_mul_div_comm, abs_mul_abs_self, eq_div_iff (by positivity)]
  linarith

/-- The tips of a repeated column lie in the span of the disk columns unless `R² = 2 i₀² + 1`. -/
lemma pair_mem_or (hR : 1 ≤ R) {i₀ j : ℤ} (hi : 0 ≤ i₀) (hj : 0 ≤ j)
    (h1 : i₀ ^ 2 + (j + 1) ^ 2 ≤ (R : ℤ) ^ 2) (h2 : (R : ℤ) ^ 2 < (i₀ + 1) ^ 2 + j ^ 2) :
    1 ≤ i₀ ∧ (pair F i₀ ∈ Submodule.span F (Set.range (dcol F R)) ∨
      (R : ℤ) ^ 2 = 2 * i₀ ^ 2 + 1) := by
  have hi1 : 1 ≤ i₀ := by
    by_contra! h
    have : i₀ = 0 := by omega
    subst this
    nlinarith
  refine ⟨hi1, ?_⟩
  set n := ((R : ℤ) ^ 2 - i₀ ^ 2).toNat with hn
  have hn' : (n : ℤ) = (R : ℤ) ^ 2 - i₀ ^ 2 := Int.toNat_of_nonneg (by nlinarith)
  set j' : ℤ := (Nat.sqrt n : ℤ) with hj'
  have h3 : j' ^ 2 ≤ n := by rw [hj']; exact_mod_cast Nat.sqrt_le' n
  have h4 : (n : ℤ) < (j' + 1) ^ 2 := by rw [hj']; exact_mod_cast Nat.lt_succ_sqrt' n
  have hj0 : 0 ≤ j' := Int.natCast_nonneg _
  have hjj : j + 1 ≤ j' := by
    by_contra! h
    have := pow_le_pow_left₀ (by omega : 0 ≤ j' + 1) (by omega : j' + 1 ≤ j + 1) 2
    linarith
  clear_value j' n
  by_cases h5 : (i₀ - 1) ^ 2 + (j' + 1) ^ 2 ≤ (R : ℤ) ^ 2
  · left
    rw [pair_eq_sub F hi1 hj (by omega) h2 (by omega) (by omega) h5]
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
  · right
    rw [not_le] at h5
    have h6 := pow_le_pow_left₀ hj (by omega : j ≤ j' - 1) 2
    ring_nf at h2 h3 h5 h6 hn'
    have h7 : i₀ ≤ j' := by omega
    have h8 : j' ≤ i₀ := by omega
    have h9 : j' = i₀ := by omega
    rw [h9] at h3 h5
    have := not_two_sq hR i₀
    have h10 : (R : ℤ) ^ 2 < 2 * i₀ ^ 2 + 2 := by nlinarith
    omega

lemma dcol_mem (R : ℕ) (n : ℕ) : ∀ j : ℤ, 0 ≤ j → (R : ℤ) + 1 - j ≤ n →
    dcol F R j ∈ Submodule.span F (Set.range (ocol F R)) := by
  induction n with
  | zero =>
    intro j hj hn
    have : dcol F R j = 0 := by
      ext i
      rw [dcol_apply, if_neg]
      · rfl
      · push_cast at hn
        nlinarith [sq_nonneg i, Int.natCast_nonneg R]
    rw [this]; exact Submodule.zero_mem _
  | succ n ih =>
    intro j hj hn
    have h1 := ih (j + 1) (by omega) (by push_cast at hn; omega)
    by_cases h : ∀ i, 0 ≤ i → i ^ 2 + (j + 1) ^ 2 ≤ (R : ℤ) ^ 2 → (i + 1) ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2
    · have := ocol_of_normal F hj h
      rw [eq_sub_iff_add_eq] at this
      rw [← this]
      exact Submodule.add_mem _ (Submodule.subset_span ⟨_, rfl⟩) h1
    · push Not at h
      obtain ⟨i₀, h2, h3, h4⟩ := h
      rw [(ocol_of_repeat F h2 hj h3 h4).2]
      exact h1

lemma finite_span_col {S : Set (ℤ × ℤ)} (hS : S.Finite) :
    Module.Finite F (Submodule.span F (Set.range (indicator F S).col)) := by
  classical
  refine Module.Finite.span_of_finite F (Set.Finite.subset
    (((hS.image Prod.snd).image (indicator F S).col).insert 0) ?_)
  rintro _ ⟨j, rfl⟩
  by_cases h : ∃ i, (i, j) ∈ S
  · obtain ⟨i, hi⟩ := h
    exact Or.inr ⟨j, ⟨(i, j), hi, rfl⟩, rfl⟩
  · left
    ext i
    exact if_neg fun h' => h ⟨i, h'⟩

/-- The rank of the centred 4-boundary indicator, over every field and at every integer radius. -/
theorem eRank_centred_inner4 (hR : 1 ≤ R) :
    ((∃ s : ℕ, 1 ≤ s ∧ R ^ 2 = 2 * s ^ 2 + 1) →
      (indicator F (inner4 (support R 0 0))).eRank = (disk F R 0 0).eRank + 1) ∧
    ((¬ ∃ s : ℕ, 1 ≤ s ∧ R ^ 2 = 2 * s ^ 2 + 1) →
      (indicator F (inner4 (support R 0 0))).eRank = (disk F R 0 0).eRank) := by
  have hfin := finite_support (R : ℝ) 0 0
  have hf1 : Module.Finite F (Submodule.span F (Set.range (disk F (R : ℝ) 0 0).col)) :=
    finite_span_col F hfin
  have hf2 : Module.Finite F
      (Submodule.span F (Set.range (indicator F (inner4 (support (R : ℝ) 0 0))).col)) :=
    finite_span_col F (hfin.subset fun _ h => h.1)
  rw [eRank_eq_finrank, eRank_eq_finrank]
  set U := Submodule.span F (Set.range (disk F (R : ℝ) 0 0).col) with hU
  set W := Submodule.span F (Set.range (indicator F (inner4 (support (R : ℝ) 0 0))).col) with hW
  have hUW : U ≤ W := by
    rw [hU, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have := dcol_mem F R (R + 1) |j| (abs_nonneg j) (by have := abs_nonneg j; push_cast; omega)
    rw [dcol_abs] at this
    exact this
  -- every outline column is in `U`, or is the exceptional pair
  have hcol : ∀ j, ocol F R j ∈ U ∨
      ∃ s : ℕ, 1 ≤ s ∧ R ^ 2 = 2 * s ^ 2 + 1 ∧ ocol F R j = pair F s := by
    intro j
    rw [← ocol_abs]
    have hj := abs_nonneg j
    by_cases h : ∀ i, 0 ≤ i → i ^ 2 + (|j| + 1) ^ 2 ≤ (R : ℤ) ^ 2 →
        (i + 1) ^ 2 + |j| ^ 2 ≤ (R : ℤ) ^ 2
    · left
      rw [ocol_of_normal F hj h]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, rfl⟩)
    · push Not at h
      obtain ⟨i₀, h2, h3, h4⟩ := h
      rw [(ocol_of_repeat F h2 hj h3 h4).1]
      obtain ⟨h5, h6 | h6⟩ := pair_mem_or F hR h2 hj h3 h4
      · exact Or.inl h6
      · right
        lift i₀ to ℕ using h2
        exact ⟨i₀, by exact_mod_cast h5, by exact_mod_cast h6, rfl⟩
  constructor
  · rintro ⟨s, hs, hRs⟩
    have hRs' : (R : ℤ) ^ 2 = 2 * (s : ℤ) ^ 2 + 1 := by exact_mod_cast hRs
    have hs' : (1 : ℤ) ≤ s := by exact_mod_cast hs
    have hpW : pair F (s : ℤ) ∈ W := by
      rw [← (ocol_of_repeat F (R := R) (i₀ := s) (j := (s : ℤ) - 1) (by omega) (by omega)
        (by nlinarith) (by nlinarith)).1]
      exact Submodule.subset_span ⟨_, rfl⟩
    have hpU : pair F (s : ℤ) ∉ U := by
      intro h
      let φ : (ℤ → F) →ₗ[F] F := LinearMap.proj (R := F) (φ := fun _ : ℤ => F) (s : ℤ) -
        LinearMap.proj (R := F) (φ := fun _ : ℤ => F) ((s : ℤ) - 1)
      have h1 : U ≤ LinearMap.ker φ := by
        rw [hU, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        show dcol F R j s - dcol F R j ((s : ℤ) - 1) = 0
        rw [dcol_apply, dcol_apply, sub_eq_zero]
        refine if_congr ⟨fun h => by nlinarith, fun h => ?_⟩ rfl rfl
        by_contra! h'
        have e := abs_nonneg j
        rw [← sq_abs j] at h h'
        have h3 : (s : ℤ) < |j| := by nlinarith
        have h4 : |j| < (s : ℤ) + 1 := by nlinarith
        omega
      have h2 : pair F (s : ℤ) (s : ℤ) - pair F (s : ℤ) ((s : ℤ) - 1) = 0 := h1 h
      have h3 : |(s : ℤ)| = s := abs_of_nonneg (by omega)
      have h4 : |(s : ℤ) - 1| = s - 1 := abs_of_nonneg (by omega)
      have h5 : (s : ℤ) - 1 ≠ s := by omega
      simp [pair, h4, h5] at h2
    have hp0 : pair F (s : ℤ) ≠ 0 := fun h => hpU (h ▸ Submodule.zero_mem _)
    have hWe : W = U ⊔ Submodule.span F {pair F (s : ℤ)} := by
      apply le_antisymm
      · rw [hW, Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        rcases hcol j with h | ⟨t, -, ht, h⟩
        · exact Submodule.mem_sup_left h
        · have : t = s := Nat.pow_left_injective (n := 2) two_ne_zero
            (show t ^ 2 = s ^ 2 by linarith)
          subst this
          refine Submodule.mem_sup_right ?_
          rw [show (indicator F (inner4 (support (R : ℝ) 0 0))).col j = pair F (t : ℤ) from h]
          exact Submodule.mem_span_singleton_self _
      · refine sup_le hUW ?_
        rw [Submodule.span_singleton_le_iff_mem]
        exact hpW
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq U (Submodule.span F {pair F (s : ℤ)})
    rw [((Submodule.disjoint_span_singleton' hp0).2 hpU).eq_bot, finrank_bot,
      finrank_span_singleton hp0, ← hWe] at h1
    exact_mod_cast h1
  · intro hno
    have hWU : W ≤ U := by
      rw [hW, Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      rcases hcol j with h | ⟨t, h1, h2, -⟩
      · exact h
      · exact absurd ⟨t, h1, h2⟩ hno
    rw [le_antisymm hWU hUW]

/-- For `R ≤ 120`, centred `inner4` has the rank of `D_R(0, 0)` except at
`R = 3, 17, 99`, where its rank is larger by one. This holds over every field, so in particular
modulo `1000003` and over `ℚ`. -/
theorem eRank_centred_inner4_le_120 (hR : 1 ≤ R) (hR' : R ≤ 120) :
    (indicator F (inner4 (support R 0 0))).eRank =
      (disk F R 0 0).eRank + if R = 3 ∨ R = 17 ∨ R = 99 then 1 else 0 := by
  obtain ⟨h1, h2⟩ := eRank_centred_inner4 F hR
  have key : ∀ r < 121, (∃ s < 121, 1 ≤ s ∧ r ^ 2 = 2 * s ^ 2 + 1) ↔ (r = 3 ∨ r = 17 ∨ r = 99) := by
    decide +kernel
  have key' := key R (by omega)
  split_ifs with h
  · obtain ⟨s, -, h3⟩ := key'.2 h
    exact h1 ⟨s, h3⟩
  · rw [add_zero]
    refine h2 fun ⟨s, h3, h4⟩ => h (key'.1 ⟨s, ?_, h3, h4⟩)
    nlinarith

end LatticeDisk
