import LatticeDisk.Support.Elimination
import LatticeDisk.Support.DiskTermRank

/-!
# The update count for lattice disks (`prop:elimination`(b), last claim)

The paper compares the count with an integral. Here it is counted by columns, which avoids square
roots: column `j` with `m_j` entries contributes `m_j (m_j - 1) / 2`.
-/

namespace LatticeDisk

variable {R : ℕ}

/-- A property of centres that is invariant under integer translation, reflection and transposition
holds everywhere if it holds for `0 ≤ a ≤ b ≤ 1/2`. -/
lemma reduce_centre (P : ℝ → ℝ → Prop) (ht : ∀ a b (m n : ℤ), P a b → P (a + m) (b + n))
    (hn : ∀ a b, P a b → P (-a) b) (hs : ∀ a b, P a b → P b a)
    (h : ∀ a b, 0 ≤ a → a ≤ b → b ≤ 1 / 2 → P a b) (a b : ℝ) : P a b := by
  have h1 : ∀ a b, 0 ≤ a → a ≤ 1 / 2 → 0 ≤ b → b ≤ 1 / 2 → P a b := fun a b h1 h2 h3 h4 =>
    (le_total a b).elim (fun h5 => h a b h1 h5 h4) fun h5 => hs _ _ (h b a h3 h5 h2)
  have key : ∀ (b : ℝ), (∀ a, 0 ≤ a → a ≤ 1 / 2 → P a b) → ∀ a, P a b := by
    intro b hb a
    have h0 := Int.fract_nonneg a
    have h1 := Int.fract_lt_one a
    have h2 := Int.fract_add_floor a
    rcases le_total (Int.fract a) (1 / 2) with h3 | h3
    · have := ht _ _ ⌊a⌋ 0 (hb _ h0 h3)
      rwa [h2, Int.cast_zero, add_zero] at this
    · have := ht _ _ (⌊a⌋ + 1) 0 (hn _ _ (hb (1 - Int.fract a) (by linarith) (by linarith)))
      rw [Int.cast_zero, add_zero] at this
      convert this using 1
      push_cast; linarith
  have h2 : ∀ b, 0 ≤ b → b ≤ 1 / 2 → ∀ a, P a b := fun b h3 h4 => key b fun a h5 h6 =>
    h1 a b h5 h6 h3 h4
  exact hs _ _ (key a (fun b' h3 h4 => hs _ _ (h2 b' h3 h4 a)) b)

/-- If the minimal box is `2R × 2R`, the term rank is `2R`, at every centre. -/
theorem termRank_of_square_box (hR : 1 ≤ R) (a b : ℝ)
    (hr : (rows (support R a b)).ncard = 2 * R) : termRank (support R a b) = 2 * R ∨
      (cols (support R a b)).ncard ≠ 2 * R := by
  revert hr
  have hcols : ∀ (f g : ℤ → ℤ) (S : Set (ℤ × ℤ)), cols (Prod.map f g '' S) = g '' cols S := by
    intro f g S; simp only [cols, Set.image_image]; rfl
  refine reduce_centre (fun a b => (rows (support R a b)).ncard = 2 * R →
    termRank (support R a b) = 2 * R ∨ (cols (support R a b)).ncard ≠ 2 * R) ?_ ?_ ?_ ?_ a b
  · intro a b m n h
    simp only [support_eq_shell] at h ⊢
    have hfin : (shell (Set.Iic ((R : ℝ) ^ 2)) a b).Finite := finite_support _ _ _
    rwa [shell_translate, rows_image, hcols, Set.ncard_image_of_injective _ (add_left_injective _),
      Set.ncard_image_of_injective _ (add_left_injective _),
      termRank_image hfin (add_left_injective _) (add_left_injective _)]
  · intro a b h
    simp only [support_eq_shell] at h ⊢
    have hfin : (shell (Set.Iic ((R : ℝ) ^ 2)) a b).Finite := finite_support _ _ _
    rwa [shell_neg_left, rows_image, hcols, Set.ncard_image_of_injective _ neg_injective,
      Set.ncard_image_of_injective _ Function.injective_id,
      termRank_image hfin neg_injective Function.injective_id]
  · intro a b h h1
    rw [cols_support]
    rw [← cols_support] at h1
    by_cases h2 : (rows (support R a b)).ncard = 2 * R
    · left
      have h3 : termRank (support R b a) = termRank (support R a b) :=
        termRank_shell_swap (Q := Set.Iic ((R : ℝ) ^ 2)) (finite_support _ _ _)
      rw [h3]
      exact (h h2).resolve_right (not_not.2 h1)
    · exact Or.inr h2
  · intro a b ha hab hb hr
    left
    by_cases h0 : (a, b) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
      exact (termRank_disk_zero hR).2.2
    · rw [(termRank_disk hR ha hab hb h0).2.2, hr]

/-! ### Sums -/

lemma two_mul_sum_range (m : ℕ) : 2 * ∑ t ∈ Finset.range m, (t : ℝ) = m * (m - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma six_mul_sum_sq (x : ℝ) (m : ℕ) : 6 * ∑ t ∈ Finset.range m, (x + t) ^ 2 =
    6 * m * x ^ 2 + 6 * x * (m * (m - 1)) + (m - 1) * m * (2 * m - 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

lemma six_mul_sum_prod (N : ℝ) (m : ℕ) :
    6 * ∑ t ∈ Finset.range m, (N - (t + 1)) * ((t : ℝ) + 1) =
      3 * N * (m * (m + 1)) - m * (m + 1) * (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, mul_add, ih]; push_cast; ring

/-- The weights `n - k` over an upward closed set of `m` ranks sum to `m (m - 1) / 2`. -/
lemma two_mul_sum_upper {n : ℕ} (U : Finset (Fin n)) (hU : ∀ i j, i ≤ j → i ∈ U → j ∈ U) :
    2 * ∑ k ∈ U, ((n : ℝ) - ((k : ℕ) + 1)) = U.card * (U.card - 1) := by
  classical
  have hmem : ∀ k, k ∈ U ↔ n - ((k : ℕ) + 1) < U.card := by
    intro k
    have h1 := mem_iff_lt_ncard (D := Fin.rev ⁻¹' (U : Set (Fin n)))
      (fun i j hij hj => hU _ _ (Fin.rev_le_rev.2 hij) hj) k.rev
    rw [Set.mem_preimage, Fin.rev_rev, Finset.mem_coe, Fin.val_rev,
      Set.ncard_preimage_of_injective_subset_range Fin.rev_injective
        (by rw [Fin.rev_surjective.range_eq]; exact Set.subset_univ _),
      Set.ncard_coe_finset] at h1
    exact h1
  rw [← two_mul_sum_range]
  congr 1
  refine Finset.sum_nbij (fun k => n - ((k : ℕ) + 1)) (fun k hk => ?_) (fun k _ l _ h => ?_)
    (fun t ht => ?_) (fun k _ => ?_)
  · exact Finset.mem_range.2 ((hmem k).1 hk)
  · simp only at h
    have := k.2; have := l.2
    exact Fin.ext (by omega)
  · have ht := Finset.mem_range.1 (Finset.mem_coe.1 ht)
    have hn : U.card ≤ n := by simpa using Finset.card_le_univ U
    refine ⟨⟨n - (t + 1), by omega⟩, (hmem _).2 ?_, ?_⟩ <;> simp only <;> omega
  · rw [Nat.cast_sub k.2]; push_cast; ring

/-- The number of lines at squared offset at most `h²` is within `1` of `2h`. -/
lemma abs_ncard_sub_le (a : ℝ) {h : ℝ} (h0 : 0 ≤ h) :
    |({i : ℤ | ((i : ℝ) - a) ^ 2 ≤ h ^ 2}.ncard : ℝ) - 2 * h| ≤ 1 := by
  have h1 : {i : ℤ | ((i : ℝ) - a) ^ 2 ≤ h ^ 2} = (Finset.Icc ⌈a - h⌉ ⌊a + h⌋ : Finset ℤ) := by
    ext i
    rw [Finset.coe_Icc, Set.mem_Icc, Int.ceil_le, Int.le_floor, Set.mem_ofPred_eq, sq_le_sq,
      abs_of_nonneg h0, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [h1, Set.ncard_coe_finset, Int.card_Icc]
  have h2 := Int.floor_le (a + h)
  have h3 := Int.lt_floor_add_one (a + h)
  have h4 := Int.le_ceil (a - h)
  have h5 := Int.ceil_lt_add_one (a - h)
  have h6 : 0 ≤ ⌊a + h⌋ + 1 - ⌈a - h⌉ := by
    have : ((-1 : ℤ) : ℝ) < ((⌊a + h⌋ + 1 - ⌈a - h⌉ : ℤ) : ℝ) := by push_cast; linarith
    have : -1 < ⌊a + h⌋ + 1 - ⌈a - h⌉ := by exact_mod_cast this
    omega
  have h7 : (((⌊a + h⌋ + 1 - ⌈a - h⌉).toNat : ℤ) : ℝ) = ((⌊a + h⌋ + 1 - ⌈a - h⌉ : ℤ) : ℝ) := by
    rw [Int.toNat_of_nonneg h6]
  rw [Int.cast_natCast] at h7
  rw [h7, abs_le]
  push_cast
  constructor <;> linarith

/-- With exactly `2R` nonempty rows and columns, the nonempty columns are `2R` consecutive integers
starting within `1` of `b - R`. -/
lemma cols_eq_Icc (hR : 1 ≤ R) {a b : ℝ} (hc : (cols (support R a b)).ncard = 2 * R) :
    cols (support R a b) = (Finset.Icc ⌈b - R⌉ (⌈b - R⌉ + (2 * R - 1)) : Finset ℤ) := by
  have hsub : cols (support R a b) ⊆ (Finset.Icc ⌈b - R⌉ ⌊b + R⌋ : Finset ℤ) := by
    intro j hj
    obtain ⟨i, hi⟩ := mem_cols.1 hj
    have hi : ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ (R : ℝ) ^ 2 := hi
    have := abs_le.1 (abs_le_of_sq_le_sq (a := (j : ℝ) - b) (b := R)
      (by nlinarith [sq_nonneg ((i : ℝ) - a)]) (by positivity))
    rw [Finset.coe_Icc]
    exact ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have e1 := Int.floor_le (b + R)
  have e2 := Int.le_ceil (b - R)
  have hle : ⌊b + R⌋ ≤ ⌈b - R⌉ + 2 * R := by
    have : (⌊b + R⌋ : ℝ) ≤ ((⌈b - R⌉ + 2 * R : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hge := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Int.card_Icc, hc] at hge
  rcases eq_or_lt_of_le hle with h | h
  · -- `b` is an integer: the box would have `2R + 1` or at most `2R - 1` columns
    exfalso
    have h1 : (⌊b + R⌋ : ℝ) = ⌈b - R⌉ + 2 * R := by exact_mod_cast h
    have h2 : (⌈b - R⌉ : ℝ) = b - R := by linarith
    have h3 : (⌊b + R⌋ : ℝ) = b + R := by linarith
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have htip : ∀ j : ℤ, ((j : ℝ) - b) ^ 2 = (R : ℝ) ^ 2 → j ∈ cols (support R a b) →
        cols (support R a b) = (Finset.Icc ⌈b - R⌉ ⌊b + R⌋ : Finset ℤ) := by
      intro j hj hm
      obtain ⟨i, hi⟩ := mem_cols.1 hm
      have hi : ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ (R : ℝ) ^ 2 := hi
      refine Set.Subset.antisymm hsub fun j' hj' => ?_
      rw [Finset.coe_Icc] at hj'
      have h4 : (⌈b - R⌉ : ℝ) ≤ j' := by exact_mod_cast hj'.1
      have h5 : (j' : ℝ) ≤ ⌊b + R⌋ := by exact_mod_cast hj'.2
      refine mem_cols.2 ⟨i, ?_⟩
      show ((i : ℝ) - a) ^ 2 + ((j' : ℝ) - b) ^ 2 ≤ (R : ℝ) ^ 2
      have : ((j' : ℝ) - b) ^ 2 ≤ (R : ℝ) ^ 2 := by apply sq_le_sq' <;> linarith
      linarith
    have hfull : ∀ j : ℤ, ((j : ℝ) - b) ^ 2 = (R : ℝ) ^ 2 → j ∉ cols (support R a b) := by
      intro j hj hm
      have h4 := congrArg Set.ncard (htip j hj hm)
      rw [hc, Set.ncard_coe_finset, Int.card_Icc] at h4
      omega
    have h5 := hfull ⌈b - R⌉ (by rw [h2]; ring)
    have h6 := hfull ⌊b + R⌋ (by rw [h3]; ring)
    have h7 : cols (support R a b) ⊆
        (Finset.Icc (⌈b - R⌉ + 1) (⌊b + R⌋ - 1) : Finset ℤ) := by
      intro j hj
      have h8 := hsub hj
      rw [Finset.coe_Icc, Set.mem_Icc] at h8 ⊢
      have h9 : j ≠ ⌈b - R⌉ := fun h => h5 (h ▸ hj)
      have h10 : j ≠ ⌊b + R⌋ := fun h => h6 (h ▸ hj)
      omega
    have h8 := Set.ncard_le_ncard h7 (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Int.card_Icc, hc] at h8
    omega
  · have h1 : ⌊b + R⌋ = ⌈b - R⌉ + (2 * R - 1) := by omega
    rw [← h1]
    refine Set.eq_of_subset_of_ncard_le hsub ?_ (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Int.card_Icc, hc]
    omega

/-- `prop:elimination`(b), last claim: for a lattice disk with a `2R × 2R` minimal box, with rows
`e 0, e 1, …` in order of increasing length `λ`, the count `∑ (n - k)(λ_(k) - k)` is
`n³ / 6 + O(n²)` with `n = 2R`; the constant `2` is valid for all `R` and all centres. -/
theorem disk_update_count (hR : 1 ≤ R) {n : ℕ} (hn : n = 2 * R) {a b : ℝ}
    (hc : (cols (support R a b)).ncard = 2 * R) (e : Fin n → ℤ) (he : Function.Injective e)
    (hrange : Set.range e = rows (support R a b))
    (hmono : Monotone fun k => {j | (e k, j) ∈ support R a b}.ncard) :
    |∑ k : Fin n, ((n : ℝ) - ((k : ℕ) + 1)) *
        (({j | (e k, j) ∈ support R a b}.ncard : ℝ) - ((k : ℕ) + 1)) -
      (n : ℝ) ^ 3 / 6| ≤ 2 * (n : ℝ) ^ 2 := by
  classical
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  set j₀ := ⌈b - R⌉ with hj₀
  have hcols := cols_eq_Icc hR hc
  set J := Finset.Icc j₀ (j₀ + (2 * R - 1)) with hJ
  -- row lengths as sums over the columns
  have hlen : ∀ k, ({j | (e k, j) ∈ support R a b}.ncard : ℝ) =
      ∑ j ∈ J, if (e k, j) ∈ support R a b then (1 : ℝ) else 0 := by
    intro k
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Nat.cast_inj,
      ← Set.ncard_coe_finset]
    congr 1
    ext j
    simp only [Set.mem_ofPred_eq, Finset.coe_filter]
    refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
    have : j ∈ (J : Set ℤ) := hcols ▸ mem_cols.2 ⟨e k, h⟩
    exact this
  let U : ℤ → Finset (Fin n) := fun j => Finset.univ.filter fun k => (e k, j) ∈ support R a b
  have hU : ∀ j, ∀ k l, k ≤ l → k ∈ U j → l ∈ U j := by
    intro j k l hkl hk
    simp only [U, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    exact (nested_disk (R : ℝ) a b (id : ℤ → ℤ) (id : ℤ → ℤ)).subset_of_ncard_le'
      (finite_support R a b) (hmono hkl) hk
  have hUcard : ∀ j ∈ J, |((U j).card : ℝ) - 2 * Real.sqrt ((R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2)| ≤ 1 ∧
      0 ≤ (R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2 := by
    intro j hj
    have hj' : j ∈ cols (support R a b) := by rw [hcols]; exact hj
    obtain ⟨i, hi⟩ := mem_cols.1 hj'
    have hi : ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ (R : ℝ) ^ 2 := hi
    have h0 : 0 ≤ (R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2 := by nlinarith [sq_nonneg ((i : ℝ) - a)]
    refine ⟨?_, h0⟩
    have h1 := abs_ncard_sub_le a (Real.sqrt_nonneg ((R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2))
    rw [Real.sq_sqrt h0] at h1
    convert h1 using 4
    rw [← Set.ncard_coe_finset, ← Set.ncard_image_of_injective _ he]
    congr 1
    ext i'
    have h2 : ((i' : ℝ) - a) ^ 2 ≤ (R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2 ↔ (i', j) ∈ support R a b := by
      rw [le_sub_iff_add_le]; rfl
    rw [Set.mem_ofPred_eq, h2]
    constructor
    · rintro ⟨k, hk, rfl⟩
      simpa [U] using hk
    · intro h
      have : i' ∈ Set.range e := hrange ▸ mem_rows.2 ⟨j, h⟩
      obtain ⟨k, rfl⟩ := this
      exact ⟨k, by simpa [U] using h, rfl⟩
  -- exchange the order of summation
  have hswap : ∑ k : Fin n, ((n : ℝ) - ((k : ℕ) + 1)) * ({j | (e k, j) ∈ support R a b}.ncard : ℝ) =
      ∑ j ∈ J, ((U j).card : ℝ) * ((U j).card - 1) / 2 := by
    simp_rw [hlen, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← two_mul_sum_upper (U j) (hU j), Finset.sum_filter]
    simp only [mul_ite, mul_one, mul_zero]
    ring
  have herr : ∀ j ∈ J, |((U j).card : ℝ) * ((U j).card - 1) / 2 -
      2 * ((R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2)| ≤ (3 * R : ℝ) := by
    intro j hj
    obtain ⟨h1, h0⟩ := hUcard j hj
    have h2 := Real.sq_sqrt h0
    have h3 := Real.sqrt_nonneg ((R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2)
    have h4 : Real.sqrt ((R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2) ≤ R :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith [sq_nonneg ((j : ℝ) - b)]⟩
    rw [← h2]
    set h := Real.sqrt ((R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2)
    obtain ⟨h5, h6⟩ := abs_le.1 h1
    have h7 : (0 : ℝ) ≤ ((U j).card : ℝ) * ((U j).card - 1) := by
      rcases Nat.eq_zero_or_pos (U j).card with h8 | h8
      · simp [h8]
      · have : (1 : ℝ) ≤ (U j).card := by exact_mod_cast h8
        exact mul_nonneg (by linarith) (by linarith)
    have h8 : (0 : ℝ) ≤ (U j).card := by positivity
    have h9 : (2 * h - 1) * (2 * h - 2) = 4 * h ^ 2 - 6 * h + 2 := by ring
    have h10 : (2 * h + 1) * (2 * h) = 4 * h ^ 2 + 2 * h := by ring
    rw [abs_le]
    constructor
    · rcases le_total h (3 / 2) with h11 | h11
      · have : h * h ≤ 3 / 2 * h := mul_le_mul_of_nonneg_right h11 h3
        rw [← pow_two] at this
        linarith
      · have := mul_le_mul (by linarith : 2 * h - 1 ≤ ((U j).card : ℝ))
          (by linarith : 2 * h - 2 ≤ ((U j).card : ℝ) - 1) (by linarith) h8
        linarith
    · rcases Nat.eq_zero_or_pos (U j).card with h11 | h11
      · have : 0 ≤ h ^ 2 := sq_nonneg h
        rw [h11]; push_cast; linarith
      · have h12 : (1 : ℝ) ≤ (U j).card := by exact_mod_cast h11
        have := mul_le_mul (by linarith : ((U j).card : ℝ) ≤ 2 * h + 1)
          (by linarith : ((U j).card : ℝ) - 1 ≤ 2 * h) (by linarith) (by linarith)
        linarith
  have hJcard : (J.card : ℝ) = 2 * R := by
    rw [hJ, Int.card_Icc, show (j₀ + (2 * (R : ℤ) - 1) + 1 - j₀).toNat = 2 * R by omega]
    push_cast; ring
  have hE : |∑ j ∈ J, ((U j).card : ℝ) * ((U j).card - 1) / 2 -
      ∑ j ∈ J, 2 * ((R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2)| ≤ (2 * R * (3 * R) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum herr).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, hJcard]
  have hsq : 6 * ∑ j ∈ J, ((j : ℝ) - b) ^ 2 = 6 * (n : ℝ) * (j₀ - b) ^ 2 +
      6 * (j₀ - b) * (n * (n - 1)) + (n - 1) * n * (2 * n - 1) := by
    rw [← six_mul_sum_sq]
    congr 1
    symm
    refine Finset.sum_nbij (fun t : ℕ => j₀ + (t : ℤ)) (fun t ht => ?_) (fun s _ t _ h => ?_)
      (fun j hj => ?_) (fun t _ => ?_)
    · have := Finset.mem_range.1 ht
      rw [hJ, Finset.mem_Icc]; omega
    · simp only at h; omega
    · have hj := Finset.mem_Icc.1 (Finset.mem_coe.1 hj)
      exact ⟨(j - j₀).toNat, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)),
        by simp only; omega⟩
    · push_cast; ring
  have hsum2 : ∑ j ∈ J, 2 * ((R : ℝ) ^ 2 - ((j : ℝ) - b) ^ 2) =
      2 * (2 * R * R ^ 2) - 2 * ∑ j ∈ J, ((j : ℝ) - b) ^ 2 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, hJcard]
    ring
  have hlin : 6 * ∑ k : Fin n, ((n : ℝ) - ((k : ℕ) + 1)) * (((k : ℕ) : ℝ) + 1) =
      3 * (n : ℝ) * (n * (n + 1)) - n * (n + 1) * (2 * n + 1) := by
    rw [← six_mul_sum_prod, Fin.sum_univ_eq_sum_range
      (fun t : ℕ => ((n : ℝ) - ((t : ℝ) + 1)) * ((t : ℝ) + 1))]
  have hsplit : ∑ k : Fin n, ((n : ℝ) - ((k : ℕ) + 1)) *
        (({j | (e k, j) ∈ support R a b}.ncard : ℝ) - ((k : ℕ) + 1)) =
      ∑ k : Fin n, ((n : ℝ) - ((k : ℕ) + 1)) * ({j | (e k, j) ∈ support R a b}.ncard : ℝ) -
      ∑ k : Fin n, ((n : ℝ) - ((k : ℕ) + 1)) * (((k : ℕ) : ℝ) + 1) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsplit, hswap]
  have hnR : (n : ℝ) = 2 * R := by rw [hn]; push_cast; ring
  have hx1 : b - R ≤ j₀ := Int.le_ceil _
  have hx2 : (j₀ : ℝ) < b - R + 1 := Int.ceil_lt_add_one _
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, (j₀ : ℝ) - b = -R + δ := ⟨j₀ - b + R, by ring⟩
  have hδ0 : 0 ≤ δ := by linarith
  have hδ1 : δ ≤ 1 := by linarith
  rw [hδ, hnR] at hsq
  rw [hnR] at hlin ⊢
  rw [hsum2] at hE
  generalize ∑ j ∈ J, ((j : ℝ) - b) ^ 2 = Q at hsq hE
  generalize ∑ j ∈ J, ((U j).card : ℝ) * ((U j).card - 1) / 2 = V at hE ⊢
  generalize ∑ k : Fin n, (2 * (R : ℝ) - ((k : ℕ) + 1)) * (((k : ℕ) : ℝ) + 1) = W at hlin ⊢
  obtain ⟨h1, h2⟩ := abs_le.1 hE
  have h3 : 0 ≤ (R : ℝ) * (δ * (1 - δ)) :=
    mul_nonneg (by linarith) (mul_nonneg hδ0 (by linarith))
  have h4 : (R : ℝ) * (δ * (1 - δ)) ≤ R * (1 / 4) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (δ - 1 / 2)]) (by linarith)
  have h5 : (R : ℝ) ≤ R ^ 2 := by nlinarith
  rw [abs_le]
  constructor <;> nlinarith

/-- The dense count `∑ (n - k)²` of multiply-subtract updates is `n³ / 3 + O(n²)`. -/
theorem dense_update_count (n : ℕ) :
    |∑ k : Fin n, ((n : ℝ) - ((k : ℕ) + 1)) * ((n : ℝ) - ((k : ℕ) + 1)) - (n : ℝ) ^ 3 / 3| ≤
      (n : ℝ) ^ 2 := by
  have h1 := six_mul_sum_sq (1 - (n : ℝ)) n
  have h2 : ∑ k : Fin n, ((n : ℝ) - ((k : ℕ) + 1)) * ((n : ℝ) - ((k : ℕ) + 1)) =
      ∑ t ∈ Finset.range n, (1 - (n : ℝ) + t) ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range
      (fun t : ℕ => ((n : ℝ) - ((t : ℝ) + 1)) * ((n : ℝ) - ((t : ℝ) + 1)))]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [h2]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rw [abs_le]
  constructor <;> nlinarith

/-- `prop:elimination`(b) for lattice disks: number the rows and columns of a `2R × 2R` minimal box
in any way. The pattern is nested with full term rank, so `outsideIn_step`, `outsideIn_updates` and
`outsideIn_generic` apply to it, and for rows sorted by increasing length the scheduled count is
`n³ / 6 + O(n²)`, `n = 2R`. -/
theorem disk_elimination (hR : 1 ≤ R) {a b : ℝ}
    (hr : (rows (support R a b)).ncard = 2 * R) (hc : (cols (support R a b)).ncard = 2 * R)
    (e f : Fin (2 * R) → ℤ) (he : Function.Injective e) (hf : Function.Injective f)
    (her : Set.range e = rows (support R a b)) (hfr : Set.range f = cols (support R a b))
    (Z : Set (Fin (2 * R) × Fin (2 * R))) (hZ : Z = {p | (e p.1, f p.2) ∈ support R a b}) :
    Nested Z ∧ termRank Z = 2 * R ∧
    ∀ p : Equiv.Perm (Fin (2 * R)), (Monotone fun k => rowLen Z (p k)) →
      |((∑ k : Fin (2 * R), (2 * R - ((k : ℕ) + 1)) * (rowLen Z (p k) - ((k : ℕ) + 1)) : ℕ) : ℝ) -
        ((2 * R : ℕ) : ℝ) ^ 3 / 6| ≤ 2 * ((2 * R : ℕ) : ℝ) ^ 2 := by
  subst hZ
  set Z : Set (Fin (2 * R) × Fin (2 * R)) := {p | (e p.1, f p.2) ∈ support R a b} with hZ
  have hnest : Nested Z := nested_disk _ _ _ e f
  have hτ : termRank Z = 2 * R := by
    refine Eq.trans ?_ ((termRank_of_square_box hR a b hr).resolve_right (not_not.2 hc))
    rw [← termRank_image (Set.toFinite Z) he hf]
    congr 1
    ext ⟨i, j⟩
    constructor
    · rintro ⟨p, hp, h⟩; rw [← h]; exact hp
    · intro h
      have h1 : i ∈ Set.range e := her ▸ mem_rows.2 ⟨j, h⟩
      have h2 : j ∈ Set.range f := hfr ▸ mem_cols.2 ⟨i, h⟩
      obtain ⟨k, rfl⟩ := h1
      obtain ⟨l, rfl⟩ := h2
      exact ⟨(k, l), h, rfl⟩
  refine ⟨hnest, hτ, fun p hp => ?_⟩
  have hlen : ∀ k, rowLen Z k = {j | (e k, j) ∈ support R a b}.ncard := by
    intro k
    rw [rowLen, ← Set.ncard_image_of_injective _ hf]
    congr 1
    ext j
    constructor
    · rintro ⟨l, hl, rfl⟩; exact hl
    · intro h
      have h2 : j ∈ Set.range f := hfr ▸ mem_cols.2 ⟨e k, h⟩
      obtain ⟨l, rfl⟩ := h2
      exact ⟨l, h, rfl⟩
  have key := disk_update_count hR rfl hc (fun k => e (p k)) (he.comp p.injective)
    (by rw [← her]; exact p.surjective.range_comp e) (by simpa only [hlen] using hp)
  convert key using 3
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := succ_le_rowLen hnest hτ p hp k
  rw [Nat.cast_mul, Nat.cast_sub k.2, Nat.cast_sub h1, hlen]
  push_cast
  ring

end LatticeDisk
