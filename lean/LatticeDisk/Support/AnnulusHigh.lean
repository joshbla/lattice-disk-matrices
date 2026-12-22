import LatticeDisk.Support.IntervalHall
import LatticeDisk.Support.TermRank

/-!
# Annulus term rank above the threshold (`thm:annulus-high`)
-/

namespace LatticeDisk

variable {R r c a b : ℝ}

/-- The number `N` of nonempty rows of `A_{R,r}(a, b)` with `|i - a| > r / √2` plus nonempty
columns with `|j - b| > r / √2`. -/
noncomputable def highLines (R r a b : ℝ) : ℕ :=
  {i | i ∈ rows (annulus R r a b) ∧ r / Real.sqrt 2 < |(i : ℝ) - a|}.ncard +
  {j | j ∈ cols (annulus R r a b) ∧ r / Real.sqrt 2 < |(j : ℝ) - b|}.ncard

/-! ### Inequalities for the two arcs -/

/-- The gap between the arcs is at least one at every offset up to `R - 1`. -/
lemma arc_gap (hrc : r ^ 2 = 2 * c ^ 2) (hr0 : 0 ≤ r) (hrR : r ≤ R - 1) {u : ℝ} (hu0 : 0 ≤ u)
    (hu : u ≤ R - 1) : Real.sqrt (r ^ 2 - u ^ 2) + 1 ≤ Real.sqrt (R ^ 2 - u ^ 2) := by
  rcases le_total u r with h | h
  · have h0 : 0 ≤ r ^ 2 - u ^ 2 := by nlinarith
    have h1 := Real.sq_sqrt h0
    have h2 := Real.sqrt_nonneg (r ^ 2 - u ^ 2)
    have h3 : Real.sqrt (r ^ 2 - u ^ 2) ≤ r := Real.sqrt_le_iff.2 ⟨hr0, by nlinarith⟩
    apply Real.le_sqrt_of_sq_le
    nlinarith
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), zero_add]
    apply Real.le_sqrt_of_sq_le
    nlinarith

/-- The block inequality behind `lem:interval-hall`'s condition. -/
lemma arc_block (hrc : r ^ 2 = 2 * c ^ 2) (hr0 : 0 ≤ r) (hrR : r ≤ R - 1) (hc : 2 ≤ c)
    (hcR : R + 1 ≤ 2 * c) {u v : ℝ} (hu : c + 1 ≤ u) (huv : u ≤ v) (hv : v ≤ R)
    (huR : u ≤ R - 1) :
    Real.sqrt (r ^ 2 - v ^ 2) + v + 1 ≤ min c (Real.sqrt (R ^ 2 - u ^ 2)) + u := by
  have hgap := arc_gap hrc hr0 hrR (by linarith : 0 ≤ u) huR
  rcases le_total v r with h | h
  · have h1 := Real.sq_sqrt (by nlinarith : 0 ≤ r ^ 2 - u ^ 2)
    have h2 := Real.sq_sqrt (by nlinarith : 0 ≤ r ^ 2 - v ^ 2)
    have h3 := Real.sqrt_nonneg (r ^ 2 - u ^ 2)
    have h4 := Real.sqrt_nonneg (r ^ 2 - v ^ 2)
    set x := Real.sqrt (r ^ 2 - u ^ 2)
    set y := Real.sqrt (r ^ 2 - v ^ 2)
    have hx : x ≤ u := by nlinarith
    have hy : y ≤ v := by nlinarith
    have h5 : y + v ≤ x + u := by
      by_contra! h6
      have h7 : (x - y) * (x + y) = (v - u) * (v + u) := by nlinarith
      have h8 : 0 ≤ v - u := by linarith
      have h9 : x - y < v - u := by linarith
      have h10 := mul_nonneg h8 (by linarith : 0 ≤ u + v - (x + y))
      rcases eq_or_lt_of_le (by linarith : 0 ≤ x + y) with h11 | h11
      · have h12 : 0 < v - u := by linarith
        have h13 := mul_pos h12 (by linarith : 0 < v + u)
        rw [← h7, ← h11, mul_zero] at h13
        exact lt_irrefl _ h13
      · nlinarith [mul_pos (by linarith : 0 < v - u - (x - y)) h11]
    have h6 : x + 1 ≤ c := by
      have : x ^ 2 ≤ (c - 1) ^ 2 := by nlinarith
      have := abs_le_of_sq_le_sq' this (by linarith)
      linarith [this.2]
    have := le_min h6 hgap
    linarith
  · rw [Real.sqrt_eq_zero_of_nonpos (by nlinarith), zero_add]
    have h1 : v + 1 - u ≤ c := by linarith
    have h2 : v + 1 - u ≤ Real.sqrt (R ^ 2 - u ^ 2) := by
      refine le_trans (by linarith : v + 1 - u ≤ R + 1 - u) (Real.le_sqrt_of_sq_le ?_)
      nlinarith [mul_nonneg (by linarith : 0 ≤ R - u - 1) (by linarith : 0 ≤ u - 1 - c)]
    have := le_min h1 h2
    linarith

/-! ### One side of the annulus -/

lemma finite_rows_annulus (R r a b : ℝ) : (rows (annulus R r a b)).Finite :=
  (finite_annulus R r a b).image _

lemma mem_rows_annulus_le {i : ℤ} (hR : 0 ≤ R) (h : i ∈ rows (annulus R r a b)) :
    |(i : ℝ) - a| ≤ R := by
  obtain ⟨j, hj⟩ := mem_rows.1 h
  have : ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ R ^ 2 := hj.2
  exact abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((j : ℝ) - b)]) hR

/-- Rows at offset above `c` matched into columns at offset in `(0, c]`, losing at most two. -/
lemma quarter (hrc : r ^ 2 = 2 * c ^ 2) (hr0 : 0 ≤ r) (hrR : r ≤ R - 1) (hc : 2 ≤ c)
    (hcR : R + 1 ≤ 2 * c) (a b : ℝ) :
    ∃ (n : ℕ) (e f : Fin n → ℤ), Function.Injective e ∧ Function.Injective f ∧
      (∀ k, c < (e k : ℝ) - a ∧ 0 < (f k : ℝ) - b ∧ (f k : ℝ) - b ≤ c ∧
        (e k, f k) ∈ annulus R r a b) ∧
      {i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a}.ncard ≤ n + 2 := by
  classical
  have hR0 : 0 ≤ R := by linarith
  set i₀ : ℤ := ⌊a + c⌋ + 1 with hi₀
  set i₁ : ℤ := ⌊a + R⌋ with hi₁
  have e1 : (i₀ : ℝ) ≤ a + c + 1 := by rw [hi₀]; push_cast; linarith [Int.floor_le (a + c)]
  have e2 : a + c < i₀ := by rw [hi₀]; push_cast; exact Int.lt_floor_add_one _
  have e3 : (i₁ : ℝ) ≤ a + R := Int.floor_le _
  -- the tip row is kept only if it has a usable cell
  let tip : Prop := ∃ j : ℤ, 0 < (j : ℝ) - b ∧ (j : ℝ) - b ≤ c ∧ (i₁, j) ∈ annulus R r a b
  obtain ⟨i₂, hi₂, htip⟩ : ∃ i₂ : ℤ, (i₂ = i₁ ∨ i₂ = i₁ - 1) ∧ (i₂ = i₁ → tip) := by
    by_cases h : tip
    · exact ⟨i₁, Or.inl rfl, fun _ => h⟩
    · exact ⟨i₁ - 1, Or.inr rfl, fun h' => by omega⟩
  set n := (i₂ - i₀).toNat with hn
  let e : Fin n → ℤ := fun k => i₀ + 1 + (k : ℕ)
  have he : ∀ k, i₀ + 1 ≤ e k ∧ e k ≤ i₂ := fun k => by
    have := k.2; simp only [e]; omega
  have heR : ∀ k, c + 1 ≤ (e k : ℝ) - a ∧ (e k : ℝ) - a ≤ R := fun k => by
    obtain ⟨h1, h2⟩ := he k
    have h1 : (i₀ : ℝ) + 1 ≤ e k := by exact_mod_cast h1
    have h2 : (e k : ℝ) ≤ i₁ := by exact_mod_cast (by omega : e k ≤ i₁)
    constructor <;> linarith
  let L : ℝ → ℝ := fun u => Real.sqrt (r ^ 2 - u ^ 2)
  let U : ℝ → ℝ := fun u => min c (Real.sqrt (R ^ 2 - u ^ 2))
  obtain ⟨f, hf, hflh⟩ := interval_hall_int (n := n)
    (fun k => ⌊b + L ((e k : ℝ) - a)⌋ + 1) (fun k => ⌊b + U ((e k : ℝ) - a)⌋) (by
      intro k₁ k₂ hk
      by_cases hlast : e k₁ = i₁
      · -- the kept tip row alone
        have hk' : k₁ = k₂ := by
          have h1 := (he k₂).2
          have h2 : (k₁ : ℕ) ≤ k₂ := hk
          have h3 : e k₂ ≤ i₁ := by omega
          simp only [e] at hlast h3
          exact Fin.ext (by omega)
        subst hk'
        obtain ⟨j, hj0, hjc, hj⟩ := htip (by have := (he k₁).2; omega)
        rw [← hlast] at hj
        have h1 : r ^ 2 < ((e k₁ : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 := hj.1
        have h2 : ((e k₁ : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ R ^ 2 := hj.2
        have h3 : L ((e k₁ : ℝ) - a) < (j : ℝ) - b := (Real.sqrt_lt' hj0).2 (by linarith)
        have h4 : (j : ℝ) - b ≤ U ((e k₁ : ℝ) - a) :=
          le_min hjc (Real.le_sqrt_of_sq_le (by linarith))
        have h5 : ⌊b + L ((e k₁ : ℝ) - a)⌋ < j := Int.floor_lt.2 (by linarith)
        have h6 : j ≤ ⌊b + U ((e k₁ : ℝ) - a)⌋ := Int.le_floor.2 (by linarith)
        omega
      · have h0 : (e k₁ : ℝ) - a ≤ R - 1 := by
          have h1 : e k₁ + 1 ≤ i₁ := by have := (he k₁).2; omega
          have h1 : (e k₁ : ℝ) + 1 ≤ i₁ := by exact_mod_cast h1
          linarith
        have h12 : (e k₂ : ℝ) - e k₁ = ((k₂ : ℕ) : ℝ) - ((k₁ : ℕ) : ℝ) := by
          simp only [e]; push_cast; ring
        have hk' : ((k₁ : ℕ) : ℝ) ≤ ((k₂ : ℕ) : ℝ) := by exact_mod_cast hk
        have h1 : L ((e k₂ : ℝ) - a) + ((e k₂ : ℝ) - a) + 1 ≤
            U ((e k₁ : ℝ) - a) + ((e k₁ : ℝ) - a) :=
          arc_block hrc hr0 hrR hc hcR (heR k₁).1 (by linarith) (heR k₂).2 h0
        have h2 := Int.floor_le (b + L ((e k₂ : ℝ) - a))
        have h3 := Int.lt_floor_add_one (b + U ((e k₁ : ℝ) - a))
        have h4 : (((k₂ : ℕ) : ℤ) : ℝ) - ((k₁ : ℕ) : ℤ) <
            (⌊b + U ((e k₁ : ℝ) - a)⌋ : ℝ) - ⌊b + L ((e k₂ : ℝ) - a)⌋ := by
          push_cast; linarith
        have h5 : ((k₂ : ℕ) : ℤ) - ((k₁ : ℕ) : ℤ) <
            ⌊b + U ((e k₁ : ℝ) - a)⌋ - ⌊b + L ((e k₂ : ℝ) - a)⌋ := by exact_mod_cast h4
        omega)
  refine ⟨n, e, f, fun k l h => Fin.ext (by simp only [e] at h; omega), hf.injective,
    fun k => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hflh k
    have h3 : b + L ((e k : ℝ) - a) < f k := by
      have : (⌊b + L ((e k : ℝ) - a)⌋ : ℝ) + 1 ≤ f k := by exact_mod_cast h1
      linarith [Int.lt_floor_add_one (b + L ((e k : ℝ) - a))]
    have h4 : (f k : ℝ) ≤ b + U ((e k : ℝ) - a) := Int.le_floor.1 h2
    have h5 : 0 ≤ L ((e k : ℝ) - a) := Real.sqrt_nonneg _
    have h6 : U ((e k : ℝ) - a) ≤ c := min_le_left _ _
    have h7 : U ((e k : ℝ) - a) ≤ Real.sqrt (R ^ 2 - ((e k : ℝ) - a) ^ 2) := min_le_right _ _
    have h8 : 0 < (f k : ℝ) - b := by linarith
    obtain ⟨h9, h10⟩ := heR k
    refine ⟨by linarith, h8, by linarith, ?_, ?_⟩
    · have := (Real.sqrt_lt' h8).1 (show Real.sqrt (r ^ 2 - ((e k : ℝ) - a) ^ 2) < _ by
        have : L ((e k : ℝ) - a) < (f k : ℝ) - b := by linarith
        exact this)
      simp only; linarith
    · have := (Real.le_sqrt' h8).1 (by linarith :
        (f k : ℝ) - b ≤ Real.sqrt (R ^ 2 - ((e k : ℝ) - a) ^ 2))
      simp only; linarith
  · have hsub : {i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a} ⊆
        (Finset.Icc i₀ i₁ : Finset ℤ) := by
      rintro i ⟨h1, h2⟩
      have h3 := (abs_le.1 (mem_rows_annulus_le hR0 h1)).2
      rw [Finset.coe_Icc]
      exact ⟨Int.floor_lt.2 (by linarith), Int.le_floor.2 (by linarith)⟩
    have := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset, Int.card_Icc] at this
    omega

/-! ### Symmetries -/

lemma annulus_neg {i j : ℤ} : (i, j) ∈ annulus R r (-a) (-b) ↔ (-i, -j) ∈ annulus R r a b := by
  have : ∀ (x : ℤ) (t : ℝ), ((-x : ℤ) - t : ℝ) ^ 2 = ((x : ℝ) - -t) ^ 2 := by
    intro x t; push_cast; ring
  simp only [annulus, Set.mem_ofPred_eq, this]

lemma annulus_swap {i j : ℤ} : (i, j) ∈ annulus R r b a ↔ (j, i) ∈ annulus R r a b := by
  simp [annulus, add_comm]

lemma cols_annulus (R r a b : ℝ) : cols (annulus R r a b) = rows (annulus R r b a) := by
  ext i; simp only [mem_rows, mem_cols, annulus_swap (a := a) (b := b)]

lemma ncard_rows_neg (R r c a b : ℝ) :
    {i : ℤ | i ∈ rows (annulus R r (-a) (-b)) ∧ c < (i : ℝ) - -a}.ncard =
    {i : ℤ | i ∈ rows (annulus R r a b) ∧ c < a - (i : ℝ)}.ncard := by
  rw [← Set.ncard_image_of_injective _ (neg_injective (G := ℤ))]
  congr 1
  ext i
  constructor
  · rintro ⟨k, ⟨h1, h2⟩, rfl⟩
    obtain ⟨j, hj⟩ := mem_rows.1 h1
    exact ⟨mem_rows.2 ⟨-j, annulus_neg.1 hj⟩, by push_cast; linarith⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨j, hj⟩ := mem_rows.1 h1
    refine ⟨-i, ⟨mem_rows.2 ⟨-j, annulus_neg.2 (by simpa using hj)⟩, by push_cast; linarith⟩,
      by simp⟩

/-- Lines beyond offset `c` split into the two sides. -/
lemma ncard_high (hc : 0 ≤ c) (S : Set ℤ) (hS : S.Finite) (a : ℝ) :
    {i : ℤ | i ∈ S ∧ c < |(i : ℝ) - a|}.ncard =
    {i : ℤ | i ∈ S ∧ c < (i : ℝ) - a}.ncard + {i : ℤ | i ∈ S ∧ c < a - (i : ℝ)}.ncard := by
  rw [← Set.ncard_union_eq _ (hS.subset fun i h => h.1) (hS.subset fun i h => h.1)]
  · congr 1
    ext i
    simp only [Set.mem_union, Set.mem_ofPred_eq, lt_abs, neg_sub]
    tauto
  · rw [Set.disjoint_left]
    rintro i ⟨-, h1⟩ ⟨-, h2⟩
    linarith

/-! ### The bounds -/

/-- The lines beyond offset `r / √2` cover the annulus. -/
theorem termRank_annulus_le_highLines (hr0 : 0 ≤ r) :
    termRank (annulus R r a b) ≤ highLines R r a b := by
  have h1 : {i : ℤ | i ∈ rows (annulus R r a b) ∧ r / Real.sqrt 2 < |(i : ℝ) - a|}.Finite :=
    ((finite_annulus R r a b).image _).subset fun i h => h.1
  have h2 : {j : ℤ | j ∈ cols (annulus R r a b) ∧ r / Real.sqrt 2 < |(j : ℝ) - b|}.Finite :=
    ((finite_annulus R r a b).image _).subset fun i h => h.1
  rw [highLines, Set.ncard_eq_toFinset_card _ h1, Set.ncard_eq_toFinset_card _ h2]
  refine termRank_le_of_cover _ _ fun i j hij => ?_
  rw [h1.mem_toFinset, h2.mem_toFinset]
  by_contra! hc
  have h3 : |(i : ℝ) - a| ≤ r / Real.sqrt 2 := by
    by_contra! h; exact hc.1 ⟨mem_rows.2 ⟨j, hij⟩, h⟩
  have h4 : |(j : ℝ) - b| ≤ r / Real.sqrt 2 := by
    by_contra! h; exact hc.2 ⟨mem_cols.2 ⟨i, hij⟩, h⟩
  have h5 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at h5 h6
  have : r ^ 2 < ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 := hij.1
  linarith

lemma ncard_side_le (hR : 0 ≤ R) (hcR : c ≤ R) (a b : ℝ) :
    ({i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a}.ncard : ℝ) ≤ R - c + 1 := by
  have hsub : {i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a} ⊆
      (Finset.Icc (⌊a + c⌋ + 1) ⌊a + R⌋ : Finset ℤ) := by
    rintro i ⟨h1, h2⟩
    have h3 := (abs_le.1 (mem_rows_annulus_le hR h1)).2
    rw [Finset.coe_Icc]
    exact ⟨Int.floor_lt.2 (by linarith), Int.le_floor.2 (by linarith)⟩
  have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
  rw [Set.ncard_coe_finset, Int.card_Icc] at h1
  have h2 : ⌊a + c⌋ ≤ ⌊a + R⌋ := Int.floor_le_floor (by linarith)
  have h3 : ({i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a}.ncard : ℤ) ≤
      ⌊a + R⌋ - ⌊a + c⌋ := by omega
  have h4 : ({i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a}.ncard : ℝ) ≤
      ⌊a + R⌋ - ⌊a + c⌋ := by exact_mod_cast h3
  linarith [Int.floor_le (a + R), Int.lt_floor_add_one (a + c)]

lemma le_ncard_side (hrc : r ^ 2 = 2 * c ^ 2) (hr0 : 0 ≤ r) (hrR : r ≤ R - 1) (hc : 0 ≤ c)
    (a b : ℝ) :
    R - c - 2 ≤ ({i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a}.ncard : ℝ) := by
  have hsub : ((Finset.Icc (⌊a + c⌋ + 1) ⌊a + (R - 1)⌋ : Finset ℤ) : Set ℤ) ⊆
      {i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a} := by
    intro i hi
    rw [Finset.coe_Icc] at hi
    have h1 : a + c < i := Int.floor_lt.1 hi.1
    have h2 : (i : ℝ) ≤ a + (R - 1) := Int.le_floor.1 hi.2
    refine ⟨mem_rows.2 ⟨⌊b + Real.sqrt (R ^ 2 - ((i : ℝ) - a) ^ 2)⌋, ?_⟩, by linarith⟩
    have h3 := arc_gap hrc hr0 hrR (u := (i : ℝ) - a) (by linarith) (by linarith)
    have h4 := Real.sqrt_nonneg (r ^ 2 - ((i : ℝ) - a) ^ 2)
    have h5 := Int.floor_le (b + Real.sqrt (R ^ 2 - ((i : ℝ) - a) ^ 2))
    have h6 := Int.lt_floor_add_one (b + Real.sqrt (R ^ 2 - ((i : ℝ) - a) ^ 2))
    set j := ⌊b + Real.sqrt (R ^ 2 - ((i : ℝ) - a) ^ 2)⌋
    have h7 : 0 < (j : ℝ) - b := by linarith
    constructor
    · have := (Real.sqrt_lt' h7).1 (by linarith :
        Real.sqrt (r ^ 2 - ((i : ℝ) - a) ^ 2) < (j : ℝ) - b)
      simp only; linarith
    · have := (Real.le_sqrt' h7).1 (by linarith :
        (j : ℝ) - b ≤ Real.sqrt (R ^ 2 - ((i : ℝ) - a) ^ 2))
      simp only; linarith
  have h1 := Set.ncard_le_ncard hsub ((finite_rows_annulus R r a b).subset fun i h => h.1)
  rw [Set.ncard_coe_finset, Int.card_Icc] at h1
  have h3 : ⌊a + (R - 1)⌋ - ⌊a + c⌋ ≤
      ({i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a}.ncard : ℤ) := by omega
  have h4 : (⌊a + (R - 1)⌋ : ℝ) - ⌊a + c⌋ ≤
      ({i : ℤ | i ∈ rows (annulus R r a b) ∧ c < (i : ℝ) - a}.ncard : ℝ) := by exact_mod_cast h3
  linarith [Int.floor_le (a + c), Int.lt_floor_add_one (a + (R - 1))]

/-- `N` as the sum over the four sides. -/
lemma highLines_eq (hr0 : 0 ≤ r) (R a b : ℝ) : highLines R r a b =
    {i : ℤ | i ∈ rows (annulus R r a b) ∧ r / Real.sqrt 2 < (i : ℝ) - a}.ncard +
    {i : ℤ | i ∈ rows (annulus R r (-a) (-b)) ∧ r / Real.sqrt 2 < (i : ℝ) - -a}.ncard +
    ({i : ℤ | i ∈ rows (annulus R r b a) ∧ r / Real.sqrt 2 < (i : ℝ) - b}.ncard +
    {i : ℤ | i ∈ rows (annulus R r (-b) (-a)) ∧ r / Real.sqrt 2 < (i : ℝ) - -b}.ncard) := by
  rw [highLines, cols_annulus, ncard_high (by positivity) _ (finite_rows_annulus _ _ _ _),
    ncard_high (by positivity) _ (finite_rows_annulus _ _ _ _), ncard_rows_neg, ncard_rows_neg]

lemma mul_sqrt_two_div (r : ℝ) : 4 * (r / Real.sqrt 2) = 2 * Real.sqrt 2 * r := by
  have : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h : (0 : ℝ) < Real.sqrt 2 := by positivity
  rw [mul_div_assoc', div_eq_iff h.ne']
  linear_combination (-2 * r) * this

lemma sq_eq_two_mul_div (r : ℝ) : r ^ 2 = 2 * (r / Real.sqrt 2) ^ 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num)]; ring

/-- `N ≤ 4R - 2√2 r + 4`, for every `0 ≤ r ≤ R`. -/
theorem highLines_le (hr0 : 0 ≤ r) (hrR : r ≤ R) (a b : ℝ) :
    (highLines R r a b : ℝ) ≤ 4 * R - 2 * Real.sqrt 2 * r + 4 := by
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hcR : r / Real.sqrt 2 ≤ R := (div_le_self hr0 hs1).trans hrR
  have hR0 := hr0.trans hrR
  rw [highLines_eq hr0]
  push_cast
  have h1 := ncard_side_le (r := r) hR0 hcR a b
  have h2 := ncard_side_le (r := r) hR0 hcR (-a) (-b)
  have h3 := ncard_side_le (r := r) hR0 hcR b a
  have h4 := ncard_side_le (r := r) hR0 hcR (-b) (-a)
  have := mul_sqrt_two_div r
  linarith

/-- `thm:annulus-high`: `N - 8 ≤ τ ≤ N` and `N = 4R - 2√2 r + θ` with `-8 ≤ θ ≤ 4`. -/
theorem annulus_high (a b : ℝ) (_hR : 3 ≤ R) (hr : 2 * Real.sqrt 2 ≤ r)
    (hrR' : R + 1 ≤ Real.sqrt 2 * r) (hrR : r ≤ R - 1) :
    (highLines R r a b ≤ termRank (annulus R r a b) + 8 ∧
      termRank (annulus R r a b) ≤ highLines R r a b) ∧
    ∃ θ : ℝ, -8 ≤ θ ∧ θ ≤ 4 ∧
      (highLines R r a b : ℝ) = 4 * R - 2 * Real.sqrt 2 * r + θ := by
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hrc := sq_eq_two_mul_div r
  have h4c := mul_sqrt_two_div r
  have hc : 2 ≤ r / Real.sqrt 2 := (le_div_iff₀ hs).2 hr
  have hcR : R + 1 ≤ 2 * (r / Real.sqrt 2) := by linarith
  refine ⟨⟨?_, termRank_annulus_le_highLines hr0⟩,
    highLines R r a b - (4 * R - 2 * Real.sqrt 2 * r), ?_, ?_, by ring⟩
  · rw [highLines_eq hr0]
    set c := r / Real.sqrt 2
    obtain ⟨n₁, e₁, f₁, he₁, hf₁, h₁, hn₁⟩ := quarter hrc hr0 hrR hc hcR a b
    obtain ⟨n₂, e₂, f₂, he₂, hf₂, h₂, hn₂⟩ := quarter hrc hr0 hrR hc hcR (-a) (-b)
    obtain ⟨n₃, e₃, f₃, he₃, hf₃, h₃, hn₃⟩ := quarter hrc hr0 hrR hc hcR b a
    obtain ⟨n₄, e₄, f₄, he₄, hf₄, h₄, hn₄⟩ := quarter hrc hr0 hrR hc hcR (-b) (-a)
    have key := le_termRank_of_injOn (finite_annulus R r a b)
      (Finset.univ : Finset ((Fin n₁ ⊕ Fin n₂) ⊕ (Fin n₃ ⊕ Fin n₄)))
      (Sum.elim (Sum.elim e₁ fun k => -e₂ k) (Sum.elim f₃ fun k => -f₄ k))
      (Sum.elim (Sum.elim f₁ fun k => -f₂ k) (Sum.elim e₃ fun k => -e₄ k)) ?_ ?_ ?_
    · simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin] at key
      omega
    · refine Function.Injective.injOn (Function.Injective.sumElim
        (Function.Injective.sumElim he₁ (neg_injective.comp he₂) fun k l h => ?_)
        (Function.Injective.sumElim hf₃ (neg_injective.comp hf₄) fun k l h => ?_)
        fun k l h => ?_)
      · obtain ⟨p, -⟩ := h₁ k
        obtain ⟨q, -⟩ := h₂ l
        have h : (e₁ k : ℝ) = -e₂ l := by exact_mod_cast h
        linarith
      · obtain ⟨-, p, -⟩ := h₃ k
        obtain ⟨-, q, -⟩ := h₄ l
        have h : (f₃ k : ℝ) = -f₄ l := by exact_mod_cast h
        linarith
      · rcases k with k | k <;> rcases l with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · obtain ⟨p, -⟩ := h₁ k
          obtain ⟨-, -, q, -⟩ := h₃ l
          have h : (e₁ k : ℝ) = f₃ l := by exact_mod_cast h
          linarith
        · obtain ⟨p, -⟩ := h₁ k
          obtain ⟨-, q, -⟩ := h₄ l
          have h : (e₁ k : ℝ) = -f₄ l := by exact_mod_cast h
          linarith
        · obtain ⟨p, -⟩ := h₂ k
          obtain ⟨-, q, -⟩ := h₃ l
          have h : -(e₂ k : ℝ) = f₃ l := by exact_mod_cast h
          linarith
        · obtain ⟨p, -⟩ := h₂ k
          obtain ⟨-, -, q, -⟩ := h₄ l
          have h : -(e₂ k : ℝ) = -f₄ l := by exact_mod_cast h
          linarith
    · refine Function.Injective.injOn (Function.Injective.sumElim
        (Function.Injective.sumElim hf₁ (neg_injective.comp hf₂) fun k l h => ?_)
        (Function.Injective.sumElim he₃ (neg_injective.comp he₄) fun k l h => ?_)
        fun k l h => ?_)
      · obtain ⟨-, p, -⟩ := h₁ k
        obtain ⟨-, q, -⟩ := h₂ l
        have h : (f₁ k : ℝ) = -f₂ l := by exact_mod_cast h
        linarith
      · obtain ⟨p, -⟩ := h₃ k
        obtain ⟨q, -⟩ := h₄ l
        have h : (e₃ k : ℝ) = -e₄ l := by exact_mod_cast h
        linarith
      · rcases k with k | k <;> rcases l with l | l <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
        · obtain ⟨-, -, p, -⟩ := h₁ k
          obtain ⟨q, -⟩ := h₃ l
          have h : (f₁ k : ℝ) = e₃ l := by exact_mod_cast h
          linarith
        · obtain ⟨-, p, -⟩ := h₁ k
          obtain ⟨q, -⟩ := h₄ l
          have h : (f₁ k : ℝ) = -e₄ l := by exact_mod_cast h
          linarith
        · obtain ⟨-, p, -⟩ := h₂ k
          obtain ⟨q, -⟩ := h₃ l
          have h : -(f₂ k : ℝ) = e₃ l := by exact_mod_cast h
          linarith
        · obtain ⟨-, -, p, -⟩ := h₂ k
          obtain ⟨q, -⟩ := h₄ l
          have h : -(f₂ k : ℝ) = -e₄ l := by exact_mod_cast h
          linarith
    · rintro ((k | k) | (k | k)) -
      · exact (h₁ k).2.2.2
      · exact annulus_neg.1 (h₂ k).2.2.2
      · exact annulus_swap.1 (h₃ k).2.2.2
      · exact annulus_swap.1 (annulus_neg.1 (h₄ k).2.2.2)
  · rw [highLines_eq hr0]
    push_cast
    have h1 := le_ncard_side hrc hr0 hrR (by linarith) a b
    have h2 := le_ncard_side hrc hr0 hrR (by linarith) (-a) (-b)
    have h3 := le_ncard_side hrc hr0 hrR (by linarith) b a
    have h4 := le_ncard_side hrc hr0 hrR (by linarith) (-b) (-a)
    linarith
  · have := highLines_le hr0 (by linarith : r ≤ R) a b
    linarith

/-- `thm:annulus-high`, last claim: `τ ≤ N - 2` at integer centres and integer radii. -/
theorem annulus_high_int {R : ℕ} (a b : ℤ) (hR : 3 ≤ R) (hr : 2 * Real.sqrt 2 ≤ r)
    (_hrR' : (R : ℝ) + 1 ≤ Real.sqrt 2 * r) (hrR : r ≤ R - 1) :
    termRank (annulus R r a b) + 2 ≤ highLines R r a b := by
  classical
  have hs1 : (1 : ℝ) ≤ Real.sqrt 2 := Real.one_le_sqrt.2 (by norm_num)
  have hr0 : 0 ≤ r := le_trans (by positivity) hr
  have hcR : r / Real.sqrt 2 < R := (div_le_self hr0 hs1).trans_lt (by linarith)
  have hR' : (3 : ℝ) ≤ R := by exact_mod_cast hR
  have hP : {i : ℤ | i ∈ rows (annulus R r a b) ∧ r / Real.sqrt 2 < |(i : ℝ) - a|}.Finite :=
    (finite_rows_annulus R r a b).subset fun i h => h.1
  have hQ : {j : ℤ | j ∈ cols (annulus R r a b) ∧ r / Real.sqrt 2 < |(j : ℝ) - b|}.Finite :=
    ((finite_annulus R r a b).image _).subset fun i h => h.1
  have hcell : ∀ e : ℤ, e ^ 2 = R ^ 2 → (a + e, b) ∈ annulus R r a b ∧
      (a, b + e) ∈ annulus R r a b := by
    intro e he
    have he : (e : ℝ) ^ 2 = R ^ 2 := by exact_mod_cast he
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> push_cast <;> nlinarith
  have hmem : ∀ e : ℤ, e ^ 2 = R ^ 2 → r / Real.sqrt 2 < |(e : ℝ)| := by
    intro e he
    have he : (e : ℝ) ^ 2 = R ^ 2 := by exact_mod_cast he
    rwa [(sq_eq_sq₀ (abs_nonneg _) (by positivity)).1 (by rw [sq_abs, he] : |(e : ℝ)| ^ 2 = R ^ 2)]
  have hm : ((-R : ℤ)) ^ 2 = R ^ 2 := by ring
  have cardlem : ∀ (P : Finset ℤ) (a : ℤ), a + R ∈ P → a + -R ∈ P →
      (insert a ((P.erase (a + R)).erase (a + -R))).card + 1 ≤ P.card := by
    intro P a h1 h2
    have h3 := Finset.card_insert_le a ((P.erase (a + R)).erase (a + -R))
    rw [Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨by omega, h2⟩),
      Finset.card_erase_of_mem h1] at h3
    have : 2 ≤ P.card := by
      rw [← Finset.card_pair (show a + (R : ℤ) ≠ a + -R by omega)]
      exact Finset.card_le_card (by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption)
    omega
  rw [highLines, Set.ncard_eq_toFinset_card _ hP, Set.ncard_eq_toFinset_card _ hQ]
  have hPm : ∀ e : ℤ, e ^ 2 = R ^ 2 → a + e ∈ hP.toFinset := fun e he =>
    hP.mem_toFinset.2 ⟨mem_rows.2 ⟨b, (hcell e he).1⟩, by
      push_cast; rw [add_sub_cancel_left]; exact hmem e he⟩
  have hQm : ∀ e : ℤ, e ^ 2 = R ^ 2 → b + e ∈ hQ.toFinset := fun e he =>
    hQ.mem_toFinset.2 ⟨mem_cols.2 ⟨a, (hcell e he).2⟩, by
      push_cast; rw [add_sub_cancel_left]; exact hmem e he⟩
  have c1 := cardlem hP.toFinset a (hPm _ rfl) (hPm _ hm)
  have c2 := cardlem hQ.toFinset b (hQm _ rfl) (hQm _ hm)
  have hcov := termRank_le_of_cover (S := annulus R r a b)
    (insert a ((hP.toFinset.erase (a + R)).erase (a + -R)))
    (insert b ((hQ.toFinset.erase (b + R)).erase (b + -R))) ?_
  · omega
  · intro i j hij
    have h0 : ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ (R : ℝ) ^ 2 := hij.2
    have h0' : (i - a) ^ 2 + (j - b) ^ 2 ≤ (R : ℤ) ^ 2 := by exact_mod_cast h0
    simp only [Finset.mem_insert, Finset.mem_erase, hP.mem_toFinset, hQ.mem_toFinset]
    by_cases hi : r / Real.sqrt 2 < |(i : ℝ) - a|
    · by_cases ht : i = a + R ∨ i = a + -R
      · right; left
        have : (i - a) ^ 2 = R ^ 2 := by rcases ht with rfl | rfl <;> ring
        have h2 : (j - b) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
        omega
      · push Not at ht
        exact Or.inl (Or.inr ⟨ht.2, ht.1, mem_rows.2 ⟨j, hij⟩, hi⟩)
    · have hj : r / Real.sqrt 2 < |(j : ℝ) - b| := by
        by_contra! hj
        have h5 := pow_le_pow_left₀ (abs_nonneg _) (not_lt.1 hi) 2
        have h6 := pow_le_pow_left₀ (abs_nonneg _) hj 2
        rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at h5 h6
        have : r ^ 2 < ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 := hij.1
        linarith
      by_cases ht : j = b + R ∨ j = b + -R
      · left; left
        have : (j - b) ^ 2 = R ^ 2 := by rcases ht with rfl | rfl <;> ring
        have h2 : (i - a) ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg _)
        have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
        omega
      · push Not at ht
        exact Or.inr (Or.inr ⟨ht.2, ht.1, mem_cols.2 ⟨i, hij⟩, hj⟩)

/-- The example after `thm:annulus-high`: at `(0, 0)` with `R = 8.5`, `r = 7.5`, all `N = 12` lines
are matched, so integrality of `R` is needed for `τ ≤ N - 2`. -/
theorem annulus_example :
    termRank (annulus 8.5 7.5 0 0) = 12 ∧ highLines 8.5 7.5 0 0 = 12 := by
  classical
  have hs : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hs1 : (1.4 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hc : (7.5 : ℝ) / Real.sqrt 2 < 6 := by rw [div_lt_iff₀ hs]; linarith
  have hs2 : Real.sqrt 2 < 1.5 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have hc' : (5 : ℝ) ≤ 7.5 / Real.sqrt 2 := by rw [le_div_iff₀ hs]; linarith
  have hmem : ∀ i j : ℤ, (i, j) ∈ annulus 8.5 7.5 0 0 ↔
      56 < i ^ 2 + j ^ 2 ∧ i ^ 2 + j ^ 2 ≤ 72 := by
    intro i j
    have h1 : (i, j) ∈ annulus 8.5 7.5 0 0 ↔
        (225 : ℝ) < ((4 * (i ^ 2 + j ^ 2) : ℤ) : ℝ) ∧ ((4 * (i ^ 2 + j ^ 2) : ℤ) : ℝ) ≤ 289 := by
      simp only [annulus, Set.mem_ofPred_eq]
      push_cast
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> nlinarith
    rw [h1]
    have h2 : (225 : ℝ) < ((4 * (i ^ 2 + j ^ 2) : ℤ) : ℝ) ↔ 225 < 4 * (i ^ 2 + j ^ 2) := by
      exact_mod_cast Iff.rfl
    have h3 : ((4 * (i ^ 2 + j ^ 2) : ℤ) : ℝ) ≤ 289 ↔ 4 * (i ^ 2 + j ^ 2) ≤ 289 := by
      exact_mod_cast Iff.rfl
    rw [h2, h3]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> omega
  have hN : highLines 8.5 7.5 0 0 ≤ 12 := by
    have hset : {i : ℤ | i ∈ rows (annulus 8.5 7.5 0 0) ∧
        (7.5 : ℝ) / Real.sqrt 2 < |(i : ℝ) - 0|} ⊆ (({6, 7, 8, -6, -7, -8} : Finset ℤ) : Set ℤ) := by
      rintro i ⟨h1, h2⟩
      obtain ⟨j, hj⟩ := mem_rows.1 h1
      have h3 := ((hmem i j).1 hj).2
      have h4 : (5 : ℝ) < ((|i| : ℤ) : ℝ) := by rw [sub_zero] at h2; push_cast; linarith
      have h4 : 5 < |i| := by exact_mod_cast h4
      have h5 : |i| < 9 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg j]) (by norm_num)
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      rcases abs_cases i with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
    have h1 := Set.ncard_le_ncard hset (Finset.finite_toSet _)
    rw [Set.ncard_coe_finset] at h1
    have h2 : ({6, 7, 8, -6, -7, -8} : Finset ℤ).card = 6 := by decide
    rw [highLines, cols_annulus]
    omega
  have hτ : 12 ≤ termRank (annulus 8.5 7.5 0 0) := by
    have := le_termRank_of_injOn (finite_annulus 8.5 7.5 0 0) (Finset.univ : Finset (Fin 12))
      ![6, 7, 8, -6, -7, -8, 5, 3, 1, -5, -3, -1] ![5, 3, 1, -5, -3, -1, 6, 7, 8, -6, -7, -8]
      (Function.Injective.injOn (by decide)) (Function.Injective.injOn (by decide))
      fun k _ => (hmem _ _).2 (by revert k; decide)
    simpa using this
  have := termRank_annulus_le_highLines (R := 8.5) (r := 7.5) (a := 0) (b := 0) (by norm_num)
  omega

end LatticeDisk
