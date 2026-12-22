import LatticeDisk.Support.DiskTermRank

/-!
# Rank-4 fillings of two disks over `GF(3)` (Section 1)

The sorted supports of `D_2(0, 0)` and `D_2(1/4, 1/4)` have the same anti-diagonal sizes, but
different numbers of nowhere-zero fillings of rank 4 over the field with three elements.
-/

open Matrix

namespace LatticeDisk

section General

variable {K : Type*} [Field K]

/-- A matrix that is a sum of `k` separable terms has rank at most `k`. -/
lemma eRank_le_of_separable {A : Matrix ℤ ℤ K} {k : ℕ} (u v : Fin k → ℤ → K)
    (h : ∀ i j, A i j = ∑ l, u l i * v l j) : A.eRank ≤ k := by
  have h1 : A.cRank ≤ (k : Cardinal) := by
    have hspan : Submodule.span K (Set.range A.col) ≤ Submodule.span K (Set.range u) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      have : A.col j = ∑ l, v l j • u l := by
        ext i
        simp [Matrix.col, h, mul_comm]
      rw [this]
      exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
    rw [cRank]
    refine (Submodule.rank_mono hspan).trans ?_
    refine (rank_span_le _).trans ?_
    simpa using Cardinal.mk_range_le_lift (f := u)
  rw [eRank]
  exact (Cardinal.toENat_le_natCast).2 h1

/-- If `A` vanishes outside the `n × n` block with rows `e` and columns `f`, then `A` has rank `n`
exactly when the block is invertible. -/
lemma eRank_eq_iff_det {A : Matrix ℤ ℤ K} {n : ℕ} (e f : Fin n → ℤ) (he : e.Injective)
    (hf : f.Injective) (h0 : ∀ i j, A i j ≠ 0 → (∃ r, e r = i) ∧ ∃ c, f c = j) :
    A.eRank = n ↔ (A.submatrix e f).det ≠ 0 := by
  classical
  have hle : A.eRank ≤ n := by
    refine eRank_le_of_separable (fun l i => if e l = i then 1 else 0) (fun l j => A (e l) j) ?_
    intro i j
    by_cases h : ∃ r, e r = i
    · obtain ⟨r, rfl⟩ := h
      simp [he.eq_iff]
    · have : A i j = 0 := by by_contra h1; exact h (h0 i j h1).1
      rw [this, eq_comm]
      exact Finset.sum_eq_zero fun l _ => by simp [show e l ≠ i from fun h2 => h ⟨l, h2⟩]
  constructor
  · intro h hdet
    obtain ⟨w, hw, hw0⟩ := Matrix.exists_vecMul_eq_zero_iff.2 hdet
    obtain ⟨p, hp⟩ := Function.ne_iff.1 hw
    -- row `e p` is a combination of the others
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := p.pos; omega⟩
    have hp : w p ≠ 0 := hp
    have h1 : A.eRank ≤ m := by
      refine eRank_le_of_separable
        (fun l i => (if e (p.succAbove l) = i then 1 else 0) +
          if e p = i then -(w (p.succAbove l) / w p) else 0)
        (fun l j => A (e (p.succAbove l)) j) ?_
      intro i j
      by_cases hi : ∃ r, e r = i
      · obtain ⟨r, rfl⟩ := hi
        rcases Fin.eq_self_or_eq_succAbove p r with rfl | ⟨l, rfl⟩
        · have hrel : ∑ q, w q * A (e q) j = 0 := by
            by_cases hj : ∃ c, f c = j
            · obtain ⟨c, rfl⟩ := hj
              have := congrFun hw0 c
              simpa [Matrix.vecMul, dotProduct] using this
            · exact Finset.sum_eq_zero fun q _ => by
                have : A (e q) j = 0 := by by_contra h2; exact hj (h0 _ _ h2).2
                simp [this]
          rw [Fin.sum_univ_succAbove _ r] at hrel
          have h3 : A (e r) j = -(∑ l, w (r.succAbove l) * A (e (r.succAbove l)) j) / w r := by
            field_simp
            linear_combination hrel
          rw [h3, neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [if_neg (fun h => Fin.succAbove_ne r l (he h)), if_pos rfl]
          ring
        · simp [he.eq_iff, (Fin.succAbove_ne p l).symm]
      · have : A i j = 0 := by by_contra h1; exact hi (h0 i j h1).1
        rw [this, eq_comm]
        exact Finset.sum_eq_zero fun l _ => by
          simp [show ∀ r, e r ≠ i from fun r h2 => hi ⟨r, h2⟩]
    rw [h] at h1
    have : m + 1 ≤ m := by exact_mod_cast h1
    omega
  · intro h
    exact le_antisymm hle (le_eRank_of_det_ne_zero h)

end General

/-! ### Counting fillings over `GF(3)` -/

/-- The value `1` or `2` read from bit `t` of `k`. -/
def bitVal (k t : ℕ) : ZMod 3 := bif k.testBit t then 2 else 1

/-- Fillings of a support with cells `L` over `GF(3)` correspond to the numbers below `2^n`. -/
theorem ncard_fillings {n : ℕ} {S : Set (ℤ × ℤ)} (L : Fin n → ℤ × ℤ) (hL : L.Injective)
    (hS : S = Set.range L) (P : Matrix ℤ ℤ (ZMod 3) → Prop) (Q : (ℕ → ZMod 3) → Bool)
    (hPQ : ∀ A k, IsFilling S A → (∀ t : Fin n, A (L t).1 (L t).2 = bitVal k t) →
      (P A ↔ Q (bitVal k) = true)) :
    {A : Matrix ℤ ℤ (ZMod 3) | IsFilling S A ∧ P A}.ncard =
      ((List.range (2 ^ n)).countP fun k => Q (bitVal k)) := by
  classical
  have h12 : ∀ x : ZMod 3, x ≠ 0 → x ≠ 2 → x = 1 := by decide
  let enc : Matrix ℤ ℤ (ZMod 3) → ℕ := fun A =>
    Nat.ofBits fun t : Fin n => decide (A (L t).1 (L t).2 = 2)
  have hlt : ∀ A, enc A < 2 ^ n := fun A => Nat.ofBits_lt_two_pow _
  have hval : ∀ A, IsFilling S A → ∀ t : Fin n, A (L t).1 (L t).2 = bitVal (enc A) t := by
    intro A hA t
    have h0 : A (L t).1 (L t).2 ≠ 0 := (hA _ _).2 (by rw [hS]; exact ⟨t, rfl⟩)
    have h1 : (enc A).testBit t = decide (A (L t).1 (L t).2 = 2) := Nat.testBit_ofBits_lt _ _ t.2
    rw [bitVal, h1]
    by_cases h : A (L t).1 (L t).2 = 2
    · simp [h]
    · simp only [h, decide_false, cond_false]; exact h12 _ h0 h
  have hinj : Set.InjOn enc {A | IsFilling S A ∧ P A} := by
    intro A hA B hB h
    ext i j
    by_cases hij : (i, j) ∈ S
    · obtain ⟨t, ht⟩ := hS ▸ hij
      have h1 := hval A hA.1 t
      have h2 := hval B hB.1 t
      rw [ht] at h1 h2
      rw [h1, h2, h]
    · rw [not_not.1 fun h => hij ((hA.1 i j).1 h), not_not.1 fun h => hij ((hB.1 i j).1 h)]
  have himg : enc '' {A | IsFilling S A ∧ P A} =
      ((List.range (2 ^ n)).filter fun k => Q (bitVal k)).toFinset := by
    ext k
    simp only [Set.mem_image, List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_range]
    constructor
    · rintro ⟨A, ⟨hA, hPA⟩, rfl⟩
      exact ⟨hlt A, (hPQ A _ hA (hval A hA)).1 hPA⟩
    · rintro ⟨hk, hQ⟩
      let A : Matrix ℤ ℤ (ZMod 3) := fun i j =>
        if h : ∃ t, L t = (i, j) then bitVal k h.choose else 0
      have hbit : ∀ t, bitVal k t ≠ 0 := by
        intro t; unfold bitVal; cases k.testBit t <;> decide
      have hAL : ∀ t : Fin n, A (L t).1 (L t).2 = bitVal k t := by
        intro t
        have h : ∃ t', L t' = ((L t).1, (L t).2) := ⟨t, rfl⟩
        have h2 : h.choose = t := hL h.choose_spec
        simp only [A, dif_pos h, h2]
      have hA : IsFilling S A := by
        intro i j
        rw [hS]
        by_cases h : ∃ t, L t = (i, j)
        · simp only [A, dif_pos h, Set.mem_range, h, iff_true]; exact hbit _
        · simp only [A, dif_neg h, Set.mem_range, h, iff_false, ne_eq, not_true, not_false_iff]
      refine ⟨A, ⟨hA, (hPQ A k hA hAL).2 hQ⟩, ?_⟩
      refine Nat.eq_of_testBit_eq fun t => ?_
      by_cases ht : t < n
      · have h1 : (enc A).testBit t = decide (A (L ⟨t, ht⟩).1 (L ⟨t, ht⟩).2 = 2) :=
          Nat.testBit_ofBits_lt _ _ ht
        rw [h1, hAL, bitVal]
        cases k.testBit t <;> decide
      · rw [Nat.testBit_lt_two_pow ((hlt A).trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 ht))),
          Nat.testBit_lt_two_pow (hk.trans_le (Nat.pow_le_pow_right (by norm_num) (not_lt.1 ht)))]
  rw [← Set.ncard_image_of_injOn hinj, himg, Set.ncard_coe_finset,
    List.toFinset_card_of_nodup (List.nodup_range.filter _), List.countP_eq_length_filter]

/-- The rows and columns of `D_2(0, 0)` in order of distance to the centre. -/
def order0 : Fin 5 → ℤ := ![0, 1, -1, 2, -2]

/-- The rows and columns of `D_2(1/4, 1/4)` in order of distance to the centre. -/
def orderQ : Fin 4 → ℤ := ![0, 1, -1, 2]

/-- The cells of `D_2(0, 0)`. -/
def cells0 : Fin 13 → ℤ × ℤ :=
  ![(0, 0), (0, 1), (0, -1), (0, 2), (0, -2), (1, 0), (1, 1), (1, -1), (-1, 0), (-1, 1), (-1, -1),
    (2, 0), (-2, 0)]

/-- The cells of `D_2(1/4, 1/4)`. -/
def cellsQ : Fin 13 → ℤ × ℤ :=
  ![(0, 0), (0, 1), (0, -1), (0, 2), (1, 0), (1, 1), (1, -1), (1, 2), (-1, 0), (-1, 1), (-1, -1),
    (2, 0), (2, 1)]

lemma support_eq_cells0 : support 2 0 0 = Set.range cells0 := by
  ext ⟨i, j⟩
  have h1 : (i, j) ∈ support 2 0 0 ↔ i ^ 2 + j ^ 2 ≤ 4 := by
    show ((i : ℝ) - 0) ^ 2 + ((j : ℝ) - 0) ^ 2 ≤ 2 ^ 2 ↔ _
    rw [← Int.cast_le (R := ℝ)]; push_cast; norm_num
  rw [h1]
  constructor
  · intro h
    have h2 : -2 ≤ i ∧ i ≤ 2 := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg j]) (by norm_num))
    have h3 : -2 ≤ j ∧ j ≤ 2 := abs_le.1 (abs_le_of_sq_le_sq (by nlinarith [sq_nonneg i]) (by norm_num))
    obtain ⟨h4, h5⟩ := h2
    obtain ⟨h6, h7⟩ := h3
    rw [Set.mem_range]
    interval_cases i <;> interval_cases j <;> first | (exfalso; revert h; decide) | decide
  · rintro ⟨t, ht⟩
    have : ∀ t, (cells0 t).1 ^ 2 + (cells0 t).2 ^ 2 ≤ 4 := by decide
    have := this t
    rwa [ht] at this

lemma support_eq_cellsQ : support 2 (1 / 4) (1 / 4) = Set.range cellsQ := by
  ext ⟨i, j⟩
  have h1 : (i, j) ∈ support 2 (1 / 4) (1 / 4) ↔ (4 * i - 1) ^ 2 + (4 * j - 1) ^ 2 ≤ 64 := by
    show ((i : ℝ) - 1 / 4) ^ 2 + ((j : ℝ) - 1 / 4) ^ 2 ≤ 2 ^ 2 ↔ _
    rw [← Int.cast_le (R := ℝ)]; push_cast
    constructor <;> intro h <;> linarith
  rw [h1]
  constructor
  · intro h
    have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := 4 * i - 1) (b := 8)
      (by nlinarith [sq_nonneg (4 * j - 1)]) (by norm_num))
    have h3 := abs_le.1 (abs_le_of_sq_le_sq (a := 4 * j - 1) (b := 8)
      (by nlinarith [sq_nonneg (4 * i - 1)]) (by norm_num))
    have h4 : -1 ≤ i := by omega
    have h5 : i ≤ 2 := by omega
    have h6 : -1 ≤ j := by omega
    have h7 : j ≤ 2 := by omega
    clear h1 h2 h3
    rw [Set.mem_range]
    interval_cases i <;> interval_cases j <;> first | (exfalso; revert h; decide) | decide
  · rintro ⟨t, ht⟩
    have : ∀ t, (4 * (cellsQ t).1 - 1) ^ 2 + (4 * (cellsQ t).2 - 1) ^ 2 ≤ 64 := by decide
    have := this t
    rwa [ht] at this

/-- The sorted support of `D_2(0, 0)` has row lengths `5, 3, 3, 1, 1`. -/
theorem sorted_support0 : (∀ i j, (i, j) ∈ support 2 0 0 → i ∈ Set.range order0 ∧ j ∈ Set.range order0) ∧
    Function.Injective order0 ∧ (Monotone fun r => |(order0 r : ℝ) - 0|) ∧
    ∀ r c, (order0 r, order0 c) ∈ support 2 0 0 ↔ (c : ℕ) < ![5, 3, 3, 1, 1] r := by
  rw [support_eq_cells0]
  refine ⟨?_, by decide, ?_, by decide⟩
  · rintro i j ⟨t, ht⟩
    have : ∀ t, (cells0 t).1 ∈ Set.range order0 ∧ (cells0 t).2 ∈ Set.range order0 := by decide
    simpa [ht] using this t
  · have : Monotone fun r => |order0 r| := by decide
    intro r s h
    have := this h
    simp only [sub_zero]
    exact_mod_cast this

/-- The sorted support of `D_2(1/4, 1/4)` has row lengths `4, 4, 3, 2`. -/
theorem sorted_supportQ : (∀ i j, (i, j) ∈ support 2 (1 / 4) (1 / 4) →
      i ∈ Set.range orderQ ∧ j ∈ Set.range orderQ) ∧
    Function.Injective orderQ ∧ (Monotone fun r => |(orderQ r : ℝ) - 1 / 4|) ∧
    ∀ r c, (orderQ r, orderQ c) ∈ support 2 (1 / 4) (1 / 4) ↔ (c : ℕ) < ![4, 4, 3, 2] r := by
  rw [support_eq_cellsQ]
  refine ⟨?_, by decide, ?_, by decide⟩
  · rintro i j ⟨t, ht⟩
    have : ∀ t, (cellsQ t).1 ∈ Set.range orderQ ∧ (cellsQ t).2 ∈ Set.range orderQ := by decide
    simpa [ht] using this t
  · have : Monotone fun r => |4 * orderQ r - 1| := by decide
    intro r s h
    have h1 : ((|4 * orderQ r - 1| : ℤ) : ℝ) ≤ (|4 * orderQ s - 1| : ℤ) := by exact_mod_cast this h
    push_cast at h1
    have h2 : ∀ x : ℝ, |4 * x - 1| = 4 * |x - 1 / 4| := fun x => by
      rw [show 4 * x - 1 = 4 * (x - 1 / 4) by ring, abs_mul]; norm_num
    rw [h2, h2] at h1
    show |(orderQ r : ℝ) - 1 / 4| ≤ |(orderQ s : ℝ) - 1 / 4|
    linarith

/-- The size of the `s`-th anti-diagonal of the shape with the given row lengths. -/
def antidiagonal {n : ℕ} (row : Fin n → ℕ) (s : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin n => (r : ℕ) ≤ s ∧ s - r < row r).card

/-- Both sorted supports have anti-diagonal sizes `1, 2, 3, 4, 3` and none further. -/
theorem antidiagonal_sizes (s : ℕ) :
    antidiagonal ![5, 3, 3, 1, 1] s = [1, 2, 3, 4, 3].getD s 0 ∧
    antidiagonal ![4, 4, 3, 2] s = [1, 2, 3, 4, 3].getD s 0 := by
  rcases lt_or_ge s 10 with h | h
  · interval_cases s <;> decide
  · constructor
    · rw [List.getD_eq_default _ _ (by simp; omega), antidiagonal, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro r _
      fin_cases r <;> simp <;> omega
    · rw [List.getD_eq_default _ _ (by simp; omega), antidiagonal, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro r _
      fin_cases r <;> simp <;> omega

lemma filling_eq_zero {S : Set (ℤ × ℤ)} {A : Matrix ℤ ℤ (ZMod 3)} (hA : IsFilling S A) {i j : ℤ}
    (h : (i, j) ∉ S) : A i j = 0 := not_not.1 fun h' => h ((hA i j).1 h')

/-- Both supports have `2^13` nowhere-zero fillings over `GF(3)`. -/
theorem ncard_fillings_total :
    {A : Matrix ℤ ℤ (ZMod 3) | IsFilling (support 2 0 0) A}.ncard = 2 ^ 13 ∧
    {A : Matrix ℤ ℤ (ZMod 3) | IsFilling (support 2 (1 / 4) (1 / 4)) A}.ncard = 2 ^ 13 := by
  have h1 := ncard_fillings cells0 (by decide) support_eq_cells0 (fun _ => True) (fun _ => true)
    (by simp)
  have h2 := ncard_fillings cellsQ (by decide) support_eq_cellsQ (fun _ => True) (fun _ => true)
    (by simp)
  simp only [and_true] at h1 h2
  rw [h1, h2]
  simp

/-- The rank-4 condition for the centred support. -/
def test0 (x : ℕ → ZMod 3) : Bool := decide (x 6 * x 10 - x 7 * x 9 ≠ 0)

/-- The rank-4 condition for the quarter shift: the sorted `4 × 4` determinant, expanded. -/
def testQ (x : ℕ → ZMod 3) : Bool :=
  decide ((x 2 * x 7 - x 3 * x 6) * (x 8 * x 12 - x 9 * x 11) +
    (x 1 * x 7 - x 3 * x 5) * (x 10 * x 11) - (x 0 * x 7 - x 3 * x 4) * (x 10 * x 12) ≠ 0)

lemma eRank_eq_four_iff0 {A : Matrix ℤ ℤ (ZMod 3)} (hA : IsFilling (support 2 0 0) A) :
    A.eRank = 4 ↔ A 1 1 * A (-1) (-1) - A 1 (-1) * A (-1) 1 ≠ 0 := by
  rw [support_eq_cells0] at hA
  have hz : ∀ i j, (i, j) ∉ Set.range cells0 → A i j = 0 := fun i j => filling_eq_zero hA
  have hin : ∀ i j, A i j ≠ 0 → (i, j) ∈ Set.range cells0 := fun i j => (hA i j).1
  have hn : ∀ i j, (i, j) ∈ Set.range cells0 → A i j ≠ 0 := fun i j => (hA i j).2
  -- a cell off row `0` and column `0` lies in the `2 × 2` block
  have hblock : ∀ i j, (i, j) ∈ Set.range cells0 → i ≠ 0 → j ≠ 0 →
      (i = 1 ∨ i = -1) ∧ (j = 1 ∨ j = -1) := by
    rintro i j ⟨t, ht⟩
    have : ∀ t, (cells0 t).1 ≠ 0 → (cells0 t).2 ≠ 0 →
      ((cells0 t).1 = 1 ∨ (cells0 t).1 = -1) ∧ ((cells0 t).2 = 1 ∨ (cells0 t).2 = -1) := by decide
    simpa [ht] using this t
  have hle : A.eRank ≤ (4 : ℕ) := by
    refine eRank_le_of_separable
      ![fun i => if i = 0 then 1 else 0, fun i => if i = 0 then 0 else A i 0,
        fun i => if i = 1 then 1 else 0, fun i => if i = -1 then 1 else 0]
      ![fun j => A 0 j, fun j => if j = 0 then 1 else 0,
        fun j => if j = 0 then 0 else A 1 j, fun j => if j = 0 then 0 else A (-1) j] ?_
    intro i j
    simp only [Fin.sum_univ_four, Matrix.cons_val]
    by_cases hi : i = 0
    · subst hi; simp
    by_cases hj : j = 0
    · subst hj; simp [hi]
    by_cases h : (i, j) ∈ Set.range cells0
    · obtain ⟨rfl | rfl, -⟩ := hblock i j h hi hj <;> simp [hj]
    · rw [hz _ _ h]
      by_cases h1 : i = 1
      · subst h1; simp [hj, hz _ _ h]
      by_cases h2 : i = -1
      · subst h2; simp [hj, hz _ _ h]
      simp [hi, hj, h1, h2]
  constructor
  · intro h hdet
    have h11 : A 1 1 ≠ 0 := hn _ _ (by decide)
    have h3 : A.eRank ≤ (3 : ℕ) := by
      refine eRank_le_of_separable
        ![fun i => if i = 0 then 1 else 0, fun i => if i = 0 then 0 else A i 0,
          fun i => if i = 1 then 1 else if i = -1 then A (-1) 1 / A 1 1 else 0]
        ![fun j => A 0 j, fun j => if j = 0 then 1 else 0, fun j => if j = 0 then 0 else A 1 j] ?_
      intro i j
      simp only [Fin.sum_univ_three, Matrix.cons_val]
      by_cases hi : i = 0
      · subst hi; simp
      by_cases hj : j = 0
      · subst hj; simp [hi]
      by_cases h' : (i, j) ∈ Set.range cells0
      · obtain ⟨rfl | rfl, rfl | rfl⟩ := hblock i j h' hi hj
        · simp
        · simp
        · simp [h11]
        · simp only [show (-1 : ℤ) ≠ 0 by decide, show (-1 : ℤ) ≠ 1 by decide, if_false, if_true,
            zero_mul, mul_zero, zero_add]
          field_simp
          linear_combination hdet
      · rw [hz _ _ h']
        by_cases h1 : i = 1
        · subst h1; simp [hj, hz _ _ h']
        by_cases h2 : i = -1
        · subst h2
          have : A 1 j = 0 := by
            by_contra h5
            obtain ⟨-, h6⟩ := hblock 1 j (hin _ _ h5) (by decide) hj
            rcases h6 with rfl | rfl <;> exact h' (by decide)
          simp [hj, this]
        simp [hi, hj, h1, h2]
    rw [h] at h3
    exact absurd h3 (by decide)
  · intro h
    refine le_antisymm hle ?_
    refine le_eRank_of_det_ne_zero (n := 4) (e := ![0, 1, -1, 2]) (f := ![2, 1, -1, 0]) ?_
    have e1 : (A.submatrix ![0, 1, -1, 2] ![2, 1, -1, 0]) =
        !![A 0 2, A 0 1, A 0 (-1), A 0 0; 0, A 1 1, A 1 (-1), A 1 0;
          0, A (-1) 1, A (-1) (-1), A (-1) 0; 0, 0, 0, A 2 0] := by
      ext r c
      fin_cases r <;> fin_cases c <;>
        first | rfl | exact hz _ _ (by decide)
    have e2 : (A.submatrix ![0, 1, -1, 2] ![2, 1, -1, 0]).det =
        A 0 2 * A 2 0 * (A 1 1 * A (-1) (-1) - A 1 (-1) * A (-1) 1) := by
      rw [e1]
      simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
      ring
    rw [e2]
    exact mul_ne_zero (mul_ne_zero (hn _ _ (by decide)) (hn _ _ (by decide))) h

lemma eRank_eq_four_iffQ {A : Matrix ℤ ℤ (ZMod 3)} (hA : IsFilling (support 2 (1 / 4) (1 / 4)) A) :
    A.eRank = 4 ↔ (A 0 (-1) * A 1 2 - A 0 2 * A 1 (-1)) * (A (-1) 0 * A 2 1 - A (-1) 1 * A 2 0) +
      (A 0 1 * A 1 2 - A 0 2 * A 1 1) * (A (-1) (-1) * A 2 0) -
      (A 0 0 * A 1 2 - A 0 2 * A 1 0) * (A (-1) (-1) * A 2 1) ≠ 0 := by
  rw [support_eq_cellsQ] at hA
  have hz : ∀ i j, (i, j) ∉ Set.range cellsQ → A i j = 0 := fun i j => filling_eq_zero hA
  have h1 := eRank_eq_iff_det (A := A) orderQ orderQ (by decide) (by decide) (by
    intro i j h
    obtain ⟨t, ht⟩ := (hA i j).1 h
    have : ∀ t, (cellsQ t).1 ∈ Set.range orderQ ∧ (cellsQ t).2 ∈ Set.range orderQ := by decide
    simpa [ht] using this t)
  have e1 : A.submatrix orderQ orderQ =
      !![A 0 0, A 0 1, A 0 (-1), A 0 2; A 1 0, A 1 1, A 1 (-1), A 1 2;
        A (-1) 0, A (-1) 1, A (-1) (-1), 0; A 2 0, A 2 1, 0, 0] := by
    ext r c
    fin_cases r <;> fin_cases c <;> first | rfl | exact hz _ _ (by decide)
  have e2 : (A.submatrix orderQ orderQ).det =
      (A 0 (-1) * A 1 2 - A 0 2 * A 1 (-1)) * (A (-1) 0 * A 2 1 - A (-1) 1 * A 2 0) +
      (A 0 1 * A 1 2 - A 0 2 * A 1 1) * (A (-1) (-1) * A 2 0) -
      (A 0 0 * A 1 2 - A 0 2 * A 1 0) * (A (-1) (-1) * A 2 1) := by
    rw [e1]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [← e2]
  exact h1

/-- Section 1: over `GF(3)` the support of `D_2(0, 0)` has exactly `4096` nowhere-zero fillings of
rank 4, and that of `D_2(1/4, 1/4)` has `5248`. -/
theorem ncard_fillings_rank_four :
    {A : Matrix ℤ ℤ (ZMod 3) | IsFilling (support 2 0 0) A ∧ A.eRank = 4}.ncard = 4096 ∧
    {A : Matrix ℤ ℤ (ZMod 3) | IsFilling (support 2 (1 / 4) (1 / 4)) A ∧ A.eRank = 4}.ncard =
      5248 := by
  constructor
  · rw [ncard_fillings cells0 (by decide) support_eq_cells0 _ test0]
    · decide +kernel
    · intro A k hA h
      rw [eRank_eq_four_iff0 hA, test0, decide_eq_true_iff,
        show A 1 1 = _ from h 6, show A (-1) (-1) = _ from h 10, show A 1 (-1) = _ from h 7,
        show A (-1) 1 = _ from h 9]
      rfl
  · rw [ncard_fillings cellsQ (by decide) support_eq_cellsQ _ testQ]
    · decide +kernel
    · intro A k hA h
      rw [eRank_eq_four_iffQ hA, testQ, decide_eq_true_iff,
        show A 0 0 = _ from h 0, show A 0 1 = _ from h 1, show A 0 (-1) = _ from h 2,
        show A 0 2 = _ from h 3, show A 1 0 = _ from h 4, show A 1 1 = _ from h 5,
        show A 1 (-1) = _ from h 6, show A 1 2 = _ from h 7, show A (-1) 0 = _ from h 8,
        show A (-1) 1 = _ from h 9, show A (-1) (-1) = _ from h 10, show A 2 0 = _ from h 11,
        show A 2 1 = _ from h 12]
      rfl

end LatticeDisk
