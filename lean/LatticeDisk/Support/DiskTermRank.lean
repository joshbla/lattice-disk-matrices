import LatticeDisk.Support.Fillings

/-!
# Term rank of the lattice disk (`thm:term-rank`)
-/

open Matrix

namespace LatticeDisk

variable {a b : ℝ} {R : ℕ}

/-- `(b - j)² ≥ b²` for the reduced coordinate `b`: the nearest line is line `0`. -/
lemma sq_le_sub_sq (h0 : 0 ≤ b) (h1 : b ≤ 1 / 2) (j : ℤ) : b ^ 2 ≤ ((j : ℝ) - b) ^ 2 := by
  rcases le_or_gt j 0 with h | h
  · have : (j : ℝ) ≤ 0 := by exact_mod_cast h
    nlinarith
  · have : (1 : ℝ) ≤ j := by exact_mod_cast h
    nlinarith

lemma mem_rows_support (h0 : 0 ≤ b) (h1 : b ≤ 1 / 2) {ρ : ℝ} {i : ℤ} :
    i ∈ rows (support ρ a b) ↔ ((i : ℝ) - a) ^ 2 + b ^ 2 ≤ ρ ^ 2 := by
  rw [mem_rows]
  constructor
  · rintro ⟨j, hj⟩
    have := sq_le_sub_sq h0 h1 j
    exact le_trans (by linarith) (show ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ ρ ^ 2 from hj)
  · intro h
    refine ⟨0, show ((i : ℝ) - a) ^ 2 + (((0 : ℤ) : ℝ) - b) ^ 2 ≤ ρ ^ 2 from ?_⟩
    push_cast
    linarith

lemma cols_support (ρ a b : ℝ) : cols (support ρ a b) = rows (support ρ b a) := by
  ext i
  simp [mem_rows, mem_cols, support, add_comm]

/-- The matching used throughout: row `i` meets column `i + R` for `i ≤ 0` and `i - R` for
`i > 0`. In sorted order it pairs row `k` with column `2R + 1 - k`. -/
def anti (R : ℕ) (i : ℤ) : ℤ := if i ≤ 0 then i + R else i - R

lemma anti_injOn (R : ℕ) : Set.InjOn (anti R) (Set.Icc (-(R : ℤ) + 1) R) := by
  intro i hi j hj h
  simp only [Set.mem_Icc] at hi hj
  unfold anti at h
  split_ifs at h <;> omega

lemma anti_mem_support (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) {i : ℤ}
    (hi : i ∈ Set.Icc (-(R : ℤ) + 1) R) (hR : i = R → b ^ 2 ≤ a * (2 * R - a)) :
    (i, anti R i) ∈ support R a b := by
  have h1 : (-(R : ℝ) + 1) ≤ i := by exact_mod_cast hi.1
  have h2 : (i : ℝ) ≤ R := by exact_mod_cast hi.2
  show ((i : ℝ) - a) ^ 2 + ((anti R i : ℤ) - b : ℝ) ^ 2 ≤ (R : ℝ) ^ 2
  unfold anti
  split_ifs with h
  · have h3 : (i : ℝ) ≤ 0 := by exact_mod_cast h
    push_cast
    have hx : 0 ≤ a - i := by linarith
    have hy : 0 ≤ i + R - b := by linarith
    have hs : (a - i) + (i + R - b) ≤ R := by linarith
    nlinarith [mul_nonneg hx hy, mul_self_le_mul_self (add_nonneg hx hy) hs]
  · push_cast
    rcases eq_or_ne i R with h3 | h3
    · have := hR h3
      have h4 : (i : ℝ) = R := by exact_mod_cast h3
      rw [h4]; nlinarith
    · have h4 : (1 : ℝ) ≤ i := by exact_mod_cast (not_le.1 h : 0 < i)
      have h5 : (i : ℝ) + 1 ≤ R := by exact_mod_cast lt_of_le_of_ne hi.2 h3
      have h6 : 0 ≤ ((i : ℝ) - b - 1 / 2) := by linarith
      have h7 : 0 ≤ ((R : ℝ) - i + a - 1) := by linarith
      nlinarith [mul_nonneg h6 h7]

lemma card_Icc_anti (R : ℕ) : (Finset.Icc (-(R : ℤ) + 1) R).card = 2 * R := by
  rw [Int.card_Icc]; omega

lemma card_Icc_anti' (hR : 1 ≤ R) : (Finset.Icc (-(R : ℤ) + 1) (R - 1)).card = 2 * R - 1 := by
  rw [Int.card_Icc]; omega

/-- The nonempty rows at a reduced centre with `b > 0`. -/
lemma rows_support_eq (hR : 1 ≤ R) (ha : 0 ≤ a) (ha' : a ≤ 1 / 2) (hb0 : 0 < b)
    (hb : b ≤ 1 / 2) : rows (support R a b) =
      if b ^ 2 ≤ a * (2 * R - a) then Set.Icc (-(R : ℤ) + 1) R
      else Set.Icc (-(R : ℤ) + 1) (R - 1) := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  ext i
  rw [mem_rows_support hb0.le hb]
  have hup : ((i : ℝ) - a) ^ 2 + b ^ 2 ≤ (R : ℝ) ^ 2 → i ∈ Set.Icc (-(R : ℤ) + 1) R := by
    intro h
    constructor
    · by_contra! h'
      have : (i : ℝ) ≤ -R := by exact_mod_cast (by omega : i ≤ -(R : ℤ))
      nlinarith
    · by_contra! h'
      have : (R : ℝ) + 1 ≤ i := by exact_mod_cast h'
      nlinarith
  have hin : i ∈ Set.Icc (-(R : ℤ) + 1) (R - 1) → ((i : ℝ) - a) ^ 2 + b ^ 2 ≤ (R : ℝ) ^ 2 := by
    rintro ⟨h1, h2⟩
    have h1' : (-(R : ℝ) + 1) ≤ i := by exact_mod_cast h1
    have h2' : (i : ℝ) ≤ R - 1 := by exact_mod_cast h2
    have : ((i : ℝ) - a) ^ 2 ≤ (R - 1 + a) ^ 2 := by
      apply sq_le_sq' <;> linarith
    nlinarith
  have hlast : ((R : ℝ) - a) ^ 2 + b ^ 2 ≤ (R : ℝ) ^ 2 ↔ b ^ 2 ≤ a * (2 * R - a) := by
    constructor <;> intro h <;> nlinarith
  split_ifs with hc
  · refine ⟨hup, fun h => ?_⟩
    rcases eq_or_ne i R with rfl | h3
    · exact_mod_cast hlast.2 hc
    · exact hin ⟨h.1, by have := h.2; omega⟩
  · refine ⟨fun h => ⟨(hup h).1, ?_⟩, hin⟩
    have h2 := (hup h).2
    rcases eq_or_ne i R with rfl | h3
    · exact absurd (hlast.1 (by exact_mod_cast h)) hc
    · omega

/-- With a positive coordinate, the nonempty lines of the other direction lie in `[-R + 1, R]`. -/
lemma mem_Icc_of_mem_rows (hR : 1 ≤ R) (hb : b ≤ 1 / 2) (ha : 0 ≤ a) (hb1 : 0 < b)
    (ha1 : a ≤ 1 / 2) {j : ℤ} (hj : j ∈ rows (support R b a)) :
    j ∈ Set.Icc (-(R : ℤ) + 1) R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [mem_rows_support ha ha1] at hj
  constructor
  · by_contra! h'
    have : (j : ℝ) ≤ -R := by exact_mod_cast (by omega : j ≤ -(R : ℤ))
    nlinarith
  · by_contra! h'
    have : (R : ℝ) + 1 ≤ j := by exact_mod_cast h'
    nlinarith

lemma ncard_Icc_int (m n : ℤ) : (Set.Icc m n).ncard = (n + 1 - m).toNat := by
  rw [← Finset.coe_Icc, Set.ncard_coe_finset, Int.card_Icc]

/-- `thm:term-rank`(a). -/
theorem termRank_disk (hR : 1 ≤ R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)
    (h0 : (a, b) ≠ (0, 0)) :
    (cols (support R a b)).ncard = 2 * R ∧
    (rows (support R a b)).ncard = (if b ^ 2 ≤ a * (2 * R - a) then 2 * R else 2 * R - 1) ∧
    termRank (support R a b) = (rows (support R a b)).ncard := by
  have hb0 : 0 < b := by
    rcases eq_or_lt_of_le (ha.trans hab) with h | h
    · exact absurd (Prod.ext (le_antisymm (hab.trans h.symm.le) ha) h.symm) h0
    · exact h
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hrows := rows_support_eq hR ha (hab.trans hb) hb0 hb
  have hcols : cols (support R a b) = Set.Icc (-(R : ℤ) + 1) R := by
    rw [cols_support]
    rcases eq_or_lt_of_le ha with h | h
    · ext j
      rw [mem_rows_support ha (hab.trans hb), ← h]
      constructor
      · intro h
        constructor
        · by_contra! h'
          have : (j : ℝ) ≤ -R := by exact_mod_cast (by omega : j ≤ -(R : ℤ))
          nlinarith
        · by_contra! h'
          have : (R : ℝ) + 1 ≤ j := by exact_mod_cast h'
          nlinarith
      · rintro ⟨h1, h2⟩
        have h1' : (-(R : ℝ) + 1) ≤ j := by exact_mod_cast h1
        have h2' : (j : ℝ) ≤ R := by exact_mod_cast h2
        have : ((j : ℝ) - b) ^ 2 ≤ R ^ 2 := by apply sq_le_sq' <;> linarith
        linarith
    · rw [rows_support_eq hR hb0.le hb h (hab.trans hb), if_pos]
      nlinarith
  refine ⟨by rw [hcols, ncard_Icc_int]; omega, ?_, ?_⟩
  · rw [hrows]
    split_ifs <;> rw [ncard_Icc_int] <;> omega
  · refine le_antisymm (termRank_le_rows (finite_support _ _ _)) ?_
    rw [hrows]
    split_ifs with hc
    · have := le_termRank_of_injOn (finite_support R a b) (Finset.Icc (-(R : ℤ) + 1) R) id (anti R)
        Function.injective_id.injOn (by simpa using anti_injOn R)
        fun i hi => anti_mem_support ha hab hb (by simpa using hi) fun _ => hc
      rw [Int.card_Icc] at this
      rwa [ncard_Icc_int]
    · have hsub : Set.Icc (-(R : ℤ) + 1) (R - 1) ⊆ Set.Icc (-(R : ℤ) + 1) R :=
        Set.Icc_subset_Icc_right (by omega)
      have := le_termRank_of_injOn (finite_support R a b) (Finset.Icc (-(R : ℤ) + 1) (R - 1)) id
        (anti R) Function.injective_id.injOn (by simpa using (anti_injOn R).mono hsub)
        fun i hi => anti_mem_support ha hab hb (hsub (by simpa using hi)) fun h => by
          have h : i = R := h
          have := (Finset.mem_Icc.1 hi).2
          omega
      rw [Int.card_Icc] at this
      rwa [ncard_Icc_int]

/-- `thm:term-rank`(b). -/
theorem termRank_disk_zero (hR : 1 ≤ R) :
    (rows (support R 0 0)).ncard = 2 * R + 1 ∧ (cols (support R 0 0)).ncard = 2 * R + 1 ∧
    termRank (support R 0 0) = 2 * R := by
  have hrows : rows (support R 0 0) = Set.Icc (-(R : ℤ)) R := by
    ext i
    rw [mem_rows_support le_rfl (by norm_num)]
    have h1 : ((i : ℝ) - 0) ^ 2 + 0 ^ 2 ≤ (R : ℝ) ^ 2 ↔ i ^ 2 ≤ (R : ℤ) ^ 2 := by
      rw [← @Int.cast_le ℝ]; push_cast; simp
    rw [h1, sq_le_sq, Nat.abs_cast, abs_le, Set.mem_Icc]
  refine ⟨by rw [hrows, ncard_Icc_int]; omega,
    by rw [cols_support, hrows, ncard_Icc_int]; omega, le_antisymm ?_ ?_⟩
  · have := termRank_le_of_cover (S := support R 0 0) (Finset.Icc (-(R : ℤ) + 1) (R - 1)) {0} ?_
    · rw [Int.card_Icc, Finset.card_singleton] at this
      omega
    · intro i j hij
      have h1 : i ∈ rows (support R 0 0) := mem_rows.2 ⟨j, hij⟩
      rw [hrows] at h1
      by_cases hj : j = 0
      · right; simp [hj]
      · left
        have h2 : i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 := by
          have : ((i : ℝ) - 0) ^ 2 + ((j : ℝ) - 0) ^ 2 ≤ (R : ℝ) ^ 2 := hij
          simp only [sub_zero] at this
          exact_mod_cast this
        have h3 : 0 < j ^ 2 := by positivity
        rw [Finset.mem_Icc]
        constructor
        · by_contra! h; nlinarith
        · by_contra! h; nlinarith
  · have := le_termRank_of_injOn (finite_support R 0 0) (Finset.Icc (-(R : ℤ) + 1) R) id (anti R)
      Function.injective_id.injOn (by simpa using anti_injOn R)
      fun i hi => anti_mem_support le_rfl le_rfl (by norm_num) (by simpa using hi)
        fun _ => by simp
    rwa [card_Icc_anti] at this

/-! ### Invertible fillings of square patterns -/

section Square

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

lemma isUnit_iff_eRank_eq (A : Matrix ι ι F) : IsUnit A ↔ A.eRank = Fintype.card ι := by
  constructor
  · intro h
    refine le_antisymm ((eRank_le_card_width A).trans (by simp)) ?_
    have := rank_of_isUnit A h
    rw [← this, ← eRank_toNat_eq_rank]
    exact ENat.natCast_toNat_le_self _
  · intro h
    obtain ⟨n, e, f, hdet, hr⟩ := exists_minor (Set.toFinite Set.univ) (A := A)
      fun _ _ _ => Set.mem_univ _
    have hn : Fintype.card (Fin n) = Fintype.card ι := by
      rw [h] at hr; simpa using (Nat.cast_injective hr).symm
    have he : Function.Injective e := by
      intro p q h
      by_contra hpq
      exact hdet (Matrix.det_zero_of_row_eq hpq (by ext k; simp [h]))
    have hf : Function.Injective f := by
      intro p q h
      by_contra hpq
      exact hdet (Matrix.det_zero_of_column_eq hpq (by intro k; simp [h]))
    let e' := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2 ⟨he, hn⟩)
    let f' := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, hn⟩)
    have h1 : IsUnit (A.submatrix e' f') :=
      (Matrix.isUnit_iff_isUnit_det _).2 (Ne.isUnit hdet)
    exact (Matrix.isUnit_submatrix_equiv e' f').1 h1

omit [DecidableEq ι] in
lemma termRank_le_card (S : Set (ι × ι)) : termRank S ≤ Fintype.card ι := by
  have := termRank_le_of_cover (S := S) Finset.univ ∅ fun i j _ => Or.inl (Finset.mem_univ i)
  simpa using this

/-- If the term rank is deficient, every filling is singular. -/
theorem not_isUnit_of_termRank_lt {S : Set (ι × ι)} (h : termRank S < Fintype.card ι)
    {A : Matrix ι ι F} (hA : IsFilling S A) : ¬ IsUnit A := by
  rw [isUnit_iff_eRank_eq]
  intro h1
  have := eRank_le_termRank (Set.toFinite S) fun i j => (hA i j).1
  rw [h1, Nat.cast_le] at this
  omega

/-- A square pattern has an invertible filling over a field with at least three elements if and
only if its term rank is full. -/
theorem exists_isUnit_filling_iff (hF : 3 ≤ ENat.card F) (S : Set (ι × ι)) :
    (∃ A : Matrix ι ι F, IsFilling S A ∧ IsUnit A) ↔ termRank S = Fintype.card ι := by
  constructor
  · rintro ⟨A, hA, hu⟩
    by_contra h
    exact not_isUnit_of_termRank_lt (lt_of_le_of_ne (termRank_le_card S) h) hA hu
  · intro h
    obtain ⟨c, hc0, hc1⟩ := exists_ne_zero_ne_one hF
    obtain ⟨A, h1, -, h2⟩ := exists_filling_eRank_eq_termRank (Set.toFinite S) one_ne_zero hc0
      hc1.symm
    exact ⟨A, h1, (isUnit_iff_eRank_eq A).2 (by rw [h2, h])⟩

/-- Generic fillings of a square pattern over an infinite field are invertible if and only if its
term rank is full. -/
theorem generic_isUnit_iff [Infinite F] (S : Set (ι × ι)) :
    (∃ P : MvPolynomial S F, P ≠ 0 ∧ ∀ A : Matrix ι ι F, IsFilling S A →
      MvPolynomial.eval (fun p : S => A p.1.1 p.1.2) P ≠ 0 → IsUnit A) ↔
      termRank S = Fintype.card ι := by
  constructor
  · rintro ⟨P, hP, h⟩
    obtain ⟨A, hA, hne⟩ := exists_filling_eval_ne_zero (Set.toFinite S) hP
    by_contra h'
    exact not_isUnit_of_termRank_lt (lt_of_le_of_ne (termRank_le_card S) h') hA (h A hA hne)
  · intro h
    obtain ⟨P, hP, h1⟩ := generic_eRank_eq_termRank F (Set.toFinite S)
    exact ⟨P, hP, fun A hA hne => (isUnit_iff_eRank_eq A).2 (by rw [h1 A hA hne, h])⟩

end Square

/-! ### Square minimal boxes at symmetric centres -/

/-- The minimal box of a pattern with equal sets of nonempty rows and columns: the pattern
restricted to these lines. -/
def squareBox (S : Set (ℤ × ℤ)) : Set (rows S × rows S) :=
  {p | (p.1.1, p.2.1) ∈ S}

lemma termRank_squareBox {S : Set (ℤ × ℤ)} (hS : S.Finite) (h : cols S = rows S) :
    termRank (squareBox S) = termRank S := by
  have hfin : Finite (rows S) := hS.image _
  rw [← termRank_image (Set.toFinite (squareBox S)) Subtype.val_injective Subtype.val_injective]
  congr 1
  ext ⟨i, j⟩
  constructor
  · rintro ⟨p, hp, h'⟩
    rw [← h']; exact hp
  · intro hij
    exact ⟨(⟨i, mem_rows.2 ⟨j, hij⟩⟩, ⟨j, h ▸ mem_cols.2 ⟨i, hij⟩⟩), hij, rfl⟩

lemma rows_image {f g : ℤ → ℤ} (S : Set (ℤ × ℤ)) : rows (Prod.map f g '' S) = f '' rows S := by
  simp only [rows, Set.image_image]; rfl

open scoped Classical in
/-- Box size and term rank at every symmetric centre `(a, a)`, `a ∈ ℝ`. -/
theorem symmetric_centre (hR : 1 ≤ R) (a : ℝ) :
    cols (support R a a) = rows (support R a a) ∧
    (rows (support R a a)).ncard = (if a ∈ Set.range ((↑) : ℤ → ℝ) then 2 * R + 1 else 2 * R) ∧
    termRank (support R a a) = 2 * R := by
  refine ⟨cols_support _ _ _, ?_⟩
  have hred : ∀ c : ℝ, 0 ≤ c → c ≤ 1 / 2 →
      (rows (support R c c)).ncard = (if c = 0 then 2 * R + 1 else 2 * R) ∧
      termRank (support R c c) = 2 * R := by
    intro c h0 h1
    split_ifs with h
    · subst h
      obtain ⟨h1, -, h2⟩ := termRank_disk_zero hR
      exact ⟨h1, h2⟩
    · obtain ⟨-, h2, h3⟩ := termRank_disk (a := c) (b := c) hR h0 le_rfl h1 (by simp [h])
      have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
      rw [if_pos (by nlinarith)] at h2
      exact ⟨h2, h3.trans h2⟩
  have h0 := Int.fract_nonneg a
  have h1 := Int.fract_lt_one a
  have hfr := Int.fract_add_floor a
  rcases le_total (Int.fract a) (1 / 2) with h2 | h2
  · have himg : support R a a =
        Prod.map (· + ⌊a⌋) (· + ⌊a⌋) '' support R (Int.fract a) (Int.fract a) := by
      have := shell_translate (Set.Iic ((R : ℝ) ^ 2)) (Int.fract a) (Int.fract a) ⌊a⌋ ⌊a⌋
      rwa [hfr] at this
    rw [himg, rows_image, Set.ncard_image_of_injective _ (add_left_injective _),
      termRank_image (finite_support _ _ _) (add_left_injective _) (add_left_injective _)]
    obtain ⟨h3, h4⟩ := hred _ h0 h2
    refine ⟨?_, h4⟩
    rw [h3]
    exact if_congr Int.fract_eq_zero_iff rfl rfl
  · set c := 1 - Int.fract a with hc
    have himg : support R a a = Prod.map (fun i => -i + (⌊a⌋ + 1)) (fun i => -i + (⌊a⌋ + 1)) ''
        support R c c := by
      have hac : a = -c + ((⌊a⌋ + 1 : ℤ) : ℝ) := by push_cast; linarith
      ext ⟨i, j⟩
      constructor
      · intro h
        refine ⟨(-i + (⌊a⌋ + 1), -j + (⌊a⌋ + 1)), ?_,
          Prod.ext (by simp only [Prod.map_apply]; ring) (by simp only [Prod.map_apply]; ring)⟩
        simp only [support, Set.mem_ofPred_eq] at h ⊢
        push_cast
        have e : ∀ x : ℝ, (-x + ((⌊a⌋ : ℝ) + 1) - c) ^ 2 = (x - a) ^ 2 := by
          intro x
          have : (⌊a⌋ : ℝ) + 1 - c = a := by linarith
          rw [show -x + ((⌊a⌋ : ℝ) + 1) - c = -(x - ((⌊a⌋ : ℝ) + 1 - c)) by ring, this, neg_sq]
        rw [e, e]; exact h
      · rintro ⟨⟨i', j'⟩, h, h'⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
        simp only [support, Set.mem_ofPred_eq] at h ⊢
        push_cast at h ⊢
        convert h using 1
        have e : ∀ x : ℝ, (-x + ((⌊a⌋ : ℝ) + 1) - a) ^ 2 = (x - c) ^ 2 := by
          intro x
          have : (⌊a⌋ : ℝ) + 1 - a = c := by linarith
          rw [show -x + ((⌊a⌋ : ℝ) + 1) - a = -(x - ((⌊a⌋ : ℝ) + 1 - a)) by ring, this, neg_sq]
        rw [e, e]
    have hinj : Function.Injective fun i : ℤ => -i + (⌊a⌋ + 1) := fun i j h => by
      simp only at h; omega
    rw [himg, rows_image, Set.ncard_image_of_injective _ hinj,
      termRank_image (finite_support _ _ _) hinj hinj]
    obtain ⟨h3, h4⟩ := hred c (by linarith) (by linarith)
    refine ⟨?_, h4⟩
    rw [h3, if_neg (by linarith), if_neg]
    intro h
    have := Int.fract_eq_zero_iff.2 h
    linarith

/-- `thm:term-rank`, last sentence: on its square minimal box at a symmetric centre `(a, a)`,
a lattice disk matrix has an invertible filling over every field with at least three elements if
and only if `a` is not an integer. -/
theorem exists_isUnit_filling_disk_iff (hR : 1 ≤ R) (a : ℝ) [Fintype (rows (support R a a))]
    (F : Type*) [Field F] (hF : 3 ≤ ENat.card F) :
    (∃ A : Matrix (rows (support R a a)) (rows (support R a a)) F,
      IsFilling (squareBox (support R a a)) A ∧ IsUnit A) ↔ a ∉ Set.range ((↑) : ℤ → ℝ) := by
  classical
  obtain ⟨h1, h2, h3⟩ := symmetric_centre hR a
  rw [exists_isUnit_filling_iff hF, termRank_squareBox (finite_support _ _ _) h1, h3,
    ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', h2]
  split_ifs with h <;> simp [h]

/-- `thm:term-rank`, last sentence, generic part (over every infinite field, in particular `ℝ`). -/
theorem generic_isUnit_disk_iff (hR : 1 ≤ R) (a : ℝ) [Fintype (rows (support R a a))]
    (F : Type*) [Field F] [Infinite F] :
    (∃ P : MvPolynomial (squareBox (support R a a)) F, P ≠ 0 ∧
      ∀ A : Matrix (rows (support R a a)) (rows (support R a a)) F,
        IsFilling (squareBox (support R a a)) A →
        MvPolynomial.eval (fun p : squareBox (support R a a) => A p.1.1 p.1.2) P ≠ 0 →
        IsUnit A) ↔ a ∉ Set.range ((↑) : ℤ → ℝ) := by
  classical
  obtain ⟨h1, h2, h3⟩ := symmetric_centre hR a
  rw [generic_isUnit_iff, termRank_squareBox (finite_support _ _ _) h1, h3,
    ← Set.toFinset_card, ← Set.ncard_eq_toFinset_card', h2]
  split_ifs with h <;> simp [h]

end LatticeDisk
