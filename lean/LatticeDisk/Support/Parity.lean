import LatticeDisk.Support.DiskTermRank

/-!
# Odd and even sizes in the lattice model (`prop:parity`)
-/

open Matrix

namespace LatticeDisk

/-- The canvas-inscribed disk: `{0, …, n-1}²`, centre `((n-1)/2, (n-1)/2)`, closed Euclidean
radius `(n-1)/2`. -/
def canvasDisk (n : ℕ) : Set (Fin n × Fin n) :=
  {p | (((p.1 : ℕ) : ℝ) - (n - 1) / 2) ^ 2 + (((p.2 : ℕ) : ℝ) - (n - 1) / 2) ^ 2
    ≤ (((n : ℝ) - 1) / 2) ^ 2}

/-- The canvas disk as a set of integer points. -/
def canvasSet (n : ℕ) : Set (ℤ × ℤ) :=
  Prod.map (fun i : Fin n => ((i : ℕ) : ℤ)) (fun i : Fin n => ((i : ℕ) : ℤ)) '' canvasDisk n

lemma val_int_injective (n : ℕ) : Function.Injective fun i : Fin n => ((i : ℕ) : ℤ) :=
  fun i j h => Fin.ext (by simpa using h)

lemma termRank_canvasSet (n : ℕ) : termRank (canvasSet n) = termRank (canvasDisk n) :=
  termRank_image (Set.toFinite _) (val_int_injective n) (val_int_injective n)

lemma mem_canvasSet {n : ℕ} {i j : ℤ} : (i, j) ∈ canvasSet n ↔
    (0 ≤ i ∧ i < n) ∧ (0 ≤ j ∧ j < n) ∧
      (2 * i - (n - 1)) ^ 2 + (2 * j - (n - 1)) ^ 2 ≤ ((n : ℤ) - 1) ^ 2 := by
  have key : ∀ i j : ℤ, ((i : ℝ) - (n - 1) / 2) ^ 2 + ((j : ℝ) - (n - 1) / 2) ^ 2
      ≤ (((n : ℝ) - 1) / 2) ^ 2 ↔
      (2 * i - (n - 1)) ^ 2 + (2 * j - (n - 1)) ^ 2 ≤ ((n : ℤ) - 1) ^ 2 := by
    intro i j
    rw [← @Int.cast_le ℝ]
    push_cast
    constructor <;> intro h <;> nlinarith
  constructor
  · rintro ⟨⟨p, q⟩, hpq, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    have h1 := p.2
    have h2 := q.2
    simp only [canvasDisk, Set.mem_ofPred_eq] at hpq
    refine ⟨⟨by positivity, by simp only; omega⟩, ⟨by positivity, by simp only; omega⟩,
      (key _ _).1 (by simpa only [Int.cast_natCast] using hpq)⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5⟩
    lift i to ℕ using h1
    lift j to ℕ using h3
    exact ⟨(⟨i, by exact_mod_cast h2⟩, ⟨j, by exact_mod_cast h4⟩),
      by simpa only [canvasDisk, Set.mem_ofPred_eq, Int.cast_natCast] using (key _ _).2 h5, rfl⟩

lemma finite_canvasSet (n : ℕ) : (canvasSet n).Finite := (Set.toFinite _).image _

/-- `prop:parity`(a), odd sizes. -/
theorem termRank_canvas_odd {n : ℕ} (hn : 3 ≤ n) (ho : Odd n) :
    termRank (canvasDisk n) = n - 1 := by
  obtain ⟨R, rfl⟩ := ho
  have hR : 1 ≤ R := by omega
  rw [← termRank_canvasSet]
  have himg : canvasSet (2 * R + 1) = Prod.map (· + (R : ℤ)) (· + (R : ℤ)) '' support R 0 0 := by
    have hmem : ∀ i j : ℤ, (i, j) ∈ support R 0 0 ↔ i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 := by
      intro i j
      rw [← @Int.cast_le ℝ]; simp [support]
    ext ⟨i, j⟩
    rw [mem_canvasSet]
    push_cast
    constructor
    · rintro ⟨-, -, h⟩
      refine ⟨(i - R, j - R), (hmem _ _).2 (by nlinarith), by simp⟩
    · rintro ⟨⟨k, l⟩, hkl, h⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rw [hmem] at hkl
      have h1 := abs_le.1 (abs_le_of_sq_le_sq (a := k) (b := R)
        (by nlinarith [sq_nonneg l]) (by positivity))
      have h2 := abs_le.1 (abs_le_of_sq_le_sq (a := l) (b := R)
        (by nlinarith [sq_nonneg k]) (by positivity))
      simp only
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, by nlinarith⟩
  rw [himg, termRank_image (finite_support _ _ _) (add_left_injective _) (add_left_injective _),
    (termRank_disk_zero hR).2.2]
  omega

/-- `prop:parity`(a), even sizes. -/
theorem termRank_canvas_even {n : ℕ} (hn : 2 ≤ n) (he : Even n) :
    termRank (canvasDisk n) = n - 2 := by
  obtain ⟨R, rfl⟩ := he
  rw [← termRank_canvasSet]
  apply le_antisymm
  · have := termRank_le_of_cover (S := canvasSet (R + R)) (Finset.Icc 1 (R + R - 2)) ∅ ?_
    · rw [Int.card_Icc, Finset.card_empty] at this
      omega
    · intro i j hij
      left
      obtain ⟨⟨h1, h2⟩, -, h3⟩ := mem_canvasSet.1 hij
      push_cast at h2 h3
      have h4 : 0 < (2 * j - (R + R - 1)) ^ 2 := by
        have : 2 * j - (R + R - 1) ≠ 0 := by omega
        positivity
      rw [Finset.mem_Icc]
      constructor
      · by_contra! h
        have : i = 0 := by omega
        subst this; nlinarith
      · by_contra! h
        have : i = R + R - 1 := by omega
        subst this; nlinarith
  · have := le_termRank_of_injOn (finite_canvasSet (R + R)) (Finset.Icc (1 : ℤ) (R + R - 2)) id
      (fun i => if i ≤ R - 1 then i + (R - 1) else i - (R - 1)) Function.injective_id.injOn
      (fun i hi j hj h => by
        rw [Finset.mem_coe, Finset.mem_Icc] at hi hj
        simp only at h
        split_ifs at h <;> omega)
      (fun i hi => by
        rw [Finset.mem_Icc] at hi
        rw [mem_canvasSet]
        simp only [id]
        push_cast
        split_ifs with h
        · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
          nlinarith [mul_nonneg (by omega : 0 ≤ i - 1) (by omega : 0 ≤ (R : ℤ) - 1 - i)]
        · refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
          nlinarith [mul_nonneg (by omega : 0 ≤ i - R) (by omega : 0 ≤ 2 * (R : ℤ) - 2 - i)])
    rw [Int.card_Icc] at this
    omega

/-- `prop:parity`(a): every filling of the canvas-inscribed disk is singular for `n ≥ 3`. -/
theorem canvas_singular {n : ℕ} (hn : 3 ≤ n) {F : Type*} [Field F] {A : Matrix (Fin n) (Fin n) F}
    (hA : IsFilling (canvasDisk n) A) : ¬ IsUnit A := by
  refine not_isUnit_of_termRank_lt ?_ hA
  rw [Fintype.card_fin]
  rcases Nat.even_or_odd n with h | h
  · rw [termRank_canvas_even (by omega) h]; omega
  · rw [termRank_canvas_odd hn h]; omega

/-- `prop:parity`(b), odd sizes: the minimal box at `(0, 0)` has odd size `2R + 1`, the term rank is
`2R`, and every filling is singular over every field. -/
theorem parity_centred {R : ℕ} (hR : 1 ≤ R) [Fintype (rows (support R 0 0))] :
    Fintype.card (rows (support R 0 0)) = 2 * R + 1 ∧ termRank (support R 0 0) = 2 * R ∧
    ∀ (F : Type*) [Field F] (A : Matrix (rows (support R 0 0)) (rows (support R 0 0)) F),
      IsFilling (squareBox (support R 0 0)) A → ¬ IsUnit A := by
  classical
  obtain ⟨h1, -, h2⟩ := termRank_disk_zero hR
  have h3 : Fintype.card (rows (support R 0 0)) = 2 * R + 1 := by
    rw [← h1, Set.ncard_eq_toFinset_card', Set.toFinset_card]
  refine ⟨h3, h2, fun F _ A hA => not_isUnit_of_termRank_lt ?_ hA⟩
  rw [termRank_squareBox (finite_support _ _ _) (cols_support _ _ _), h2, h3]
  omega

/-- `prop:parity`(b), even sizes: the minimal box at `(1/2, 1/2)` has even size `2R`, the term rank
is `2R`, invertible fillings exist over every field with at least three elements, and generic
fillings over `ℝ` are invertible. -/
theorem parity_half {R : ℕ} (hR : 1 ≤ R) [Fintype (rows (support R (1 / 2) (1 / 2)))] :
    Fintype.card (rows (support R (1 / 2) (1 / 2))) = 2 * R ∧
    termRank (support R (1 / 2) (1 / 2)) = 2 * R ∧
    (∀ (F : Type*) [Field F], 3 ≤ ENat.card F →
      ∃ A : Matrix (rows (support R (1 / 2) (1 / 2))) (rows (support R (1 / 2) (1 / 2))) F,
        IsFilling (squareBox (support R (1 / 2) (1 / 2))) A ∧ IsUnit A) ∧
    ∃ P : MvPolynomial (squareBox (support R (1 / 2) (1 / 2))) ℝ, P ≠ 0 ∧
      ∀ A : Matrix (rows (support R (1 / 2) (1 / 2))) (rows (support R (1 / 2) (1 / 2))) ℝ,
        IsFilling (squareBox (support R (1 / 2) (1 / 2))) A →
        MvPolynomial.eval (fun p : squareBox (support R (1 / 2) (1 / 2)) => A p.1.1 p.1.2) P ≠ 0 →
        IsUnit A := by
  classical
  have hhalf : (1 / 2 : ℝ) ∉ Set.range ((↑) : ℤ → ℝ) := by
    rintro ⟨n, hn⟩
    have h2 : (2 * n : ℝ) = 1 := by rw [hn]; norm_num
    have h2 : 2 * n = 1 := by exact_mod_cast h2
    omega
  obtain ⟨-, h1, h2⟩ := symmetric_centre hR (1 / 2)
  rw [if_neg hhalf] at h1
  refine ⟨?_, h2, fun F _ hF => (exists_isUnit_filling_disk_iff hR _ F hF).2 hhalf,
    (generic_isUnit_disk_iff hR _ ℝ).2 hhalf⟩
  rw [← h1, Set.ncard_eq_toFinset_card', Set.toFinset_card]

end LatticeDisk
