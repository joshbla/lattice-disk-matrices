import LatticeDisk.Support.Invariants
import LatticeDisk.Extremes.Min

/-!
# Claims made in passing in Sections 1, 2 and 4

The minimal box, separable filters, the leading terms, the points changed by a shift, and the
max-plus rank and chord counts at the extremal centres.
-/

open Matrix Filter Topology

namespace LatticeDisk

/-- Section 1: for integer `R ≥ 1` and a centre in `[0, 1/2]²`, the disk lies in `[-R, R]²`. -/
theorem support_subset_box {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    support (R : ℝ) a b ⊆ Set.Icc (-(R : ℤ)) R ×ˢ Set.Icc (-(R : ℤ)) R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have key : ∀ (c : ℝ) (i : ℤ), c ∈ Set.Icc (0 : ℝ) (1 / 2) → ((i : ℝ) - c) ^ 2 ≤ (R : ℝ) ^ 2 →
      i ∈ Set.Icc (-(R : ℤ)) R := by
    intro c i hc h
    obtain ⟨h1, h2⟩ := abs_le.1 (abs_le_of_sq_le_sq h (by linarith))
    constructor
    · exact_mod_cast (by linarith [hc.1] : (-(R : ℝ)) ≤ i)
    · have : (i : ℝ) < R + 1 := by linarith [hc.2]
      have : i < R + 1 := by exact_mod_cast this
      omega
  rintro ⟨i, j⟩ h
  have h : ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ (R : ℝ) ^ 2 := h
  exact ⟨key a i ha (by nlinarith [sq_nonneg ((j : ℝ) - b)]),
    key b j hb (by nlinarith [sq_nonneg ((i : ℝ) - a)])⟩

/-- Section 1: over any field the rank is the least number of separable (rank-one) filters
`u_l(i) v_l(j)` whose sum is the disk. -/
theorem isLeast_separable (F : Type*) [Field F] (ρ a b : ℝ) :
    ∃ r : ℕ, (disk F ρ a b).eRank = r ∧
      IsLeast {k : ℕ | ∃ u v : Fin k → ℤ → F, ∀ i j, disk F ρ a b i j = ∑ l, u l i * v l j} r := by
  classical
  refine ⟨_, eRank_disk F ρ a b, ?_, ?_⟩
  · obtain ⟨e, f, -, -, hef⟩ := exists_triangular ρ a b
    refine ⟨fun l i => if ∀ j, (i, j) ∈ support ρ a b ↔ (e l, j) ∈ support ρ a b then 1 else 0,
      fun l j => disk F ρ a b (e l) j, fun i j => ?_⟩
    by_cases hij : (i, j) ∈ support ρ a b
    · obtain ⟨q, hq⟩ := exists_row_eq hef hij
      rw [Finset.sum_eq_single q]
      · dsimp only
        rw [if_pos hq]
        have : (e q, j) ∈ support ρ a b := (hq j).1 hij
        simp [disk, hij, this]
      · intro l _ hl
        dsimp only
        rw [if_neg, zero_mul]
        intro h
        apply hl
        have hh : ∀ j, (e l, j) ∈ support ρ a b ↔ (e q, j) ∈ support ρ a b := fun j' =>
          (h j').symm.trans (hq j')
        exact le_antisymm ((hef q l).1 ((hh _).1 ((hef l l).2 le_rfl)))
          ((hef l q).1 ((hh _).2 ((hef q q).2 le_rfl)))
      · simp
    · rw [show disk F ρ a b i j = 0 by simp [disk, hij], eq_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      dsimp only
      split_ifs with h
      · have : (e l, j) ∉ support ρ a b := fun h' => hij ((h j).2 h')
        simp [disk, this]
      · simp
  · rintro k ⟨u, v, h⟩
    obtain ⟨e, f, -, -, h1, h2⟩ := exists_unitriangular_minor F ρ a b
    set T := (disk F ρ a b).submatrix e f
    have hT : T.det = 1 := by
      rw [Matrix.det_of_isLowerTriangular T fun p q hpq => h2 p q hpq]
      exact Finset.prod_eq_one fun p _ => h1 p
    have hr : T.rank = (corners ρ a b).ncard := by
      rw [Matrix.rank_of_isUnit T ((Matrix.isUnit_iff_isUnit_det T).2 (by simp [hT])),
        Fintype.card_fin]
    have hf : T = (Matrix.of fun p l => u l (e p)) * (Matrix.of fun l q => v l (f q)) := by
      ext p q
      simp [T, Matrix.mul_apply, h]
    rw [← hr, hf]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_le_width _))

/-! ### Leading terms -/

/-- Sections 1 and 2: `(2 - √2) R` is the leading term of the centred rank and of the minimum
rank. -/
theorem leading_term (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) :
    |((disk F (R : ℝ) 0 0).eRank.toNat : ℝ) - (2 - Real.sqrt 2) * R| ≤ 2 ∧
    |((disk F (R : ℝ) 0 (1 / 2)).eRank.toNat : ℝ) - (2 - Real.sqrt 2) * R| ≤ 1 := by
  have h2 : Real.sqrt 2 ≤ 2 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hx : 0 ≤ Real.sqrt 2 * (R : ℝ) := by positivity
  have hx2 : Real.sqrt 2 * (R : ℝ) ≤ 2 * R := by nlinarith
  constructor
  · rw [eRank_disk_origin F hR, ENat.toNat_natCast]
    have h3 := Nat.floor_le hx
    have h4 := Nat.lt_floor_add_one (Real.sqrt 2 * (R : ℝ))
    have h5 : ⌊Real.sqrt 2 * (R : ℝ)⌋₊ ≤ 2 * R + 1 := by
      have : (⌊Real.sqrt 2 * (R : ℝ)⌋₊ : ℝ) ≤ 2 * R + 1 := by linarith
      exact_mod_cast this
    rw [Nat.cast_sub h5, abs_le]
    push_cast
    constructor <;> linarith
  · rw [eRank_disk_zero_half_round F hR, ENat.toNat_natCast]
    have h3 := abs_le.1 (abs_sub_round (Real.sqrt 2 * (R : ℝ)))
    have h0 : 0 ≤ round (Real.sqrt 2 * (R : ℝ)) := by
      have : (-1 : ℝ) < round (Real.sqrt 2 * (R : ℝ)) := by linarith [h3.2]
      have : (-1 : ℤ) < round (Real.sqrt 2 * (R : ℝ)) := by exact_mod_cast this
      omega
    obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h0
    rw [hn] at h3 ⊢
    rw [Int.toNat_natCast]
    simp only [Int.cast_natCast] at h3
    have h5 : n ≤ 2 * R := by
      have : (n : ℝ) < 2 * R + 1 := by linarith [h3.1]
      have : n < 2 * R + 1 := by exact_mod_cast this
      omega
    rw [Nat.cast_sub h5, abs_le]
    push_cast
    constructor <;> linarith [h3.1, h3.2]

/-- The quarter shift has twice the minimum rank, or one more. -/
theorem quarter_eq_two_mul_zero_half (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) :
    ∃ q z : ℕ, (disk F (R : ℝ) (1 / 4) (1 / 4)).eRank = q ∧ (disk F (R : ℝ) 0 (1 / 2)).eRank = z ∧
      (q = 2 * z ∨ q = 2 * z + 1) := by
  refine ⟨_, _, eRank_disk_quarter F hR, eRank_disk_zero_half F hR, ?_⟩
  have := floor_sqrt_eight_mul_lt_three_mul hR
  rw [nat_ceil_div_two]
  omega

/-- The quarter shift nearly doubles the centred rank: it has twice that rank, less two or three. -/
theorem quarter_eq_two_mul_origin (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) :
    ∃ q z : ℕ, (disk F (R : ℝ) (1 / 4) (1 / 4)).eRank = q ∧ (disk F (R : ℝ) 0 0).eRank = z ∧
      (q + 2 = 2 * z ∨ q + 3 = 2 * z) := by
  refine ⟨_, _, eRank_disk_quarter F hR, eRank_disk_origin F hR, ?_⟩
  have := floor_sqrt_eight_mul_lt_three_mul hR
  rw [floor_sqrt_two_mul_eq]
  omega

/-! ### Max-plus rank and chord counts at the extremal centres -/

/-- Section 4: at integer `R ≥ 1` the quarter shift has max-plus rank and distinct chord count
`4R - ⌊√8 R⌋`, and at `(0, 1/2)` both are `2R - round(√2 R)`. By `quarter_eq_two_mul_zero_half`
the first is twice the second, or one more. -/
theorem maxPlus_chord_extremal {R : ℕ} (hR : 1 ≤ R) :
    (IsLeast {k | MaxPlusFactor (tropicalDisk (R : ℝ) (1 / 4) (1 / 4)) k}
        (4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊) ∧
      {n : ℕ | 0 < n ∧ ∃ i, (chord (R : ℝ) (1 / 4) (1 / 4) i).ncard = n}.ncard =
        4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊) ∧
    (IsLeast {k | MaxPlusFactor (tropicalDisk (R : ℝ) 0 (1 / 2)) k}
        (2 * R - (round (Real.sqrt 2 * (R : ℝ))).toNat) ∧
      {n : ℕ | 0 < n ∧ ∃ i, (chord (R : ℝ) 0 (1 / 2) i).ncard = n}.ncard =
        2 * R - (round (Real.sqrt 2 * (R : ℝ))).toNat) := by
  have key : ∀ (a b : ℝ) (r : ℕ), (disk ℚ (R : ℝ) a b).eRank = r →
      IsLeast {k | MaxPlusFactor (tropicalDisk (R : ℝ) a b) k} r ∧
      {n : ℕ | 0 < n ∧ ∃ i, (chord (R : ℝ) a b i).ncard = n}.ncard = r := by
    intro a b r h
    obtain ⟨r', h1, h2⟩ := isLeast_maxPlusFactor ℚ (R : ℝ) a b
    have h3 := ncard_chord_lengths ℚ (R : ℝ) a b
    rw [h] at h1 h3
    have h1 : r = r' := by exact_mod_cast h1
    subst h1
    exact ⟨h2, by exact_mod_cast h3.symm⟩
  exact ⟨key _ _ _ (eRank_disk_quarter ℚ hR), key _ _ _ (eRank_disk_zero_half_round ℚ hR)⟩

/-! ### Points changed by a shift -/

/-- The lattice points within `δ` of the circle of radius `R` about `z`. -/
def nearCircle (R δ : ℝ) (z : ℝ × ℝ) : Set (ℤ × ℤ) :=
  {p | |Real.sqrt (((p.1 : ℝ) - z.1) ^ 2 + ((p.2 : ℝ) - z.2) ^ 2) - R| ≤ δ}

/-- Shifting the centre from `z` to `w`, at Euclidean distance at most `δ`, changes only entries
within `δ` of the circumference. -/
theorem changed_subset_nearCircle (F : Type*) [Field F] {R δ : ℝ} (hR : 0 ≤ R) {z w : ℝ × ℝ}
    (hzw : Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ≤ δ) :
    {p : ℤ × ℤ | disk F R z.1 z.2 p.1 p.2 ≠ disk F R w.1 w.2 p.1 p.2} ⊆ nearCircle R δ z := by
  intro p hp
  have tri : ∀ x y s t : ℝ, Real.sqrt ((x + s) ^ 2 + (y + t) ^ 2) ≤
      Real.sqrt (x ^ 2 + y ^ 2) + Real.sqrt (s ^ 2 + t ^ 2) := by
    intro x y s t
    have := norm_add_le (⟨x, y⟩ : ℂ) ⟨s, t⟩
    simpa [Complex.norm_def, Complex.normSq_apply, ← sq] using this
  have hmem : ∀ v : ℝ × ℝ, p ∈ support R v.1 v.2 ↔
      Real.sqrt (((p.1 : ℝ) - v.1) ^ 2 + ((p.2 : ℝ) - v.2) ^ 2) ≤ R := fun v =>
    (Real.sqrt_le_left hR).symm
  have h1 := tri ((p.1 : ℝ) - z.1) ((p.2 : ℝ) - z.2) (z.1 - w.1) (z.2 - w.2)
  have h2 := tri ((p.1 : ℝ) - w.1) ((p.2 : ℝ) - w.2) (-(z.1 - w.1)) (-(z.2 - w.2))
  rw [neg_sq, neg_sq] at h2
  simp only [sub_add_sub_cancel, show ∀ x y u : ℝ, x - u + -(y - u) = x - y by intros; ring] at h1 h2
  have h3 : ¬ (p ∈ support R z.1 z.2 ↔ p ∈ support R w.1 w.2) := by
    intro h
    apply hp
    classical
    simp only [disk]
    exact if_congr h rfl rfl
  rw [hmem, hmem] at h3
  show |_| ≤ δ
  rw [abs_le]
  by_cases h4 : Real.sqrt (((p.1 : ℝ) - z.1) ^ 2 + ((p.2 : ℝ) - z.2) ^ 2) ≤ R
  · have h5 := not_le.1 fun h => h3 (iff_of_true h4 h)
    constructor <;> linarith
  · have h5 : Real.sqrt (((p.1 : ℝ) - w.1) ^ 2 + ((p.2 : ℝ) - w.2) ^ 2) ≤ R := by
      by_contra h
      exact h3 (iff_of_false h4 h)
    constructor <;> linarith

/-- A set whose second coordinates lie in an interval of length `A`, and whose points with equal
second coordinate are within `L`, has at most `(A + 1)(L + 1)` points. -/
private lemma ncard_le_of_fibres {S : Set (ℤ × ℤ)} {c A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L)
    (h1 : ∀ p ∈ S, |(p.2 : ℝ) - c| ≤ A)
    (h2 : ∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → |(p.1 : ℝ) - q.1| ≤ L) :
    S.Finite ∧ (S.ncard : ℝ) ≤ (2 * A + 1) * (2 * L + 1) := by
  classical
  have hI : ∀ (x B : ℝ), 0 ≤ B → ((Finset.Icc ⌈x - B⌉ ⌊x + B⌋).card : ℝ) ≤ 2 * B + 1 := by
    intro x B hB
    rw [Int.card_Icc]
    have h3 := Int.floor_le (x + B)
    have h4 := Int.le_ceil (x - B)
    rcases le_total (⌊x + B⌋ + 1 - ⌈x - B⌉) 0 with h | h
    · rw [Int.toNat_of_nonpos h]; push_cast; linarith
    · have : (((⌊x + B⌋ + 1 - ⌈x - B⌉).toNat : ℤ) : ℝ) = ((⌊x + B⌋ + 1 - ⌈x - B⌉ : ℤ) : ℝ) := by
        rw [Int.toNat_of_nonneg h]
      rw [Int.cast_natCast] at this
      rw [this]; push_cast; linarith
  have hsel : ∀ j : ℤ, ∃ x : ℝ, ∀ p ∈ S, p.2 = j → |(p.1 : ℝ) - x| ≤ L := by
    intro j
    by_cases h : ∃ q ∈ S, q.2 = j
    · obtain ⟨q, hq, rfl⟩ := h
      exact ⟨q.1, fun p hp h => h2 p hp q hq h⟩
    · exact ⟨0, fun p hp hj => (h ⟨p, hp, hj⟩).elim⟩
  choose x hx using hsel
  let T : Finset (ℤ × ℤ) := (Finset.Icc ⌈c - A⌉ ⌊c + A⌋).biUnion fun j =>
    (Finset.Icc ⌈x j - L⌉ ⌊x j + L⌋).image fun i => (i, j)
  have hST : S ⊆ T := by
    rintro ⟨i, j⟩ hp
    have h3 := abs_le.1 (h1 _ hp)
    have h4 := abs_le.1 (hx j _ hp rfl)
    simp only at h3 h4
    simp only [T, Finset.coe_biUnion, Set.mem_iUnion, Finset.coe_image, Set.mem_image,
      Finset.mem_coe, Finset.mem_Icc]
    exact ⟨j, ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, i,
      ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩, rfl⟩
  refine ⟨T.finite_toSet.subset hST, ?_⟩
  have h5 : S.ncard ≤ T.card := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hST T.finite_toSet
  calc (S.ncard : ℝ) ≤ T.card := by exact_mod_cast h5
    _ ≤ ∑ j ∈ Finset.Icc ⌈c - A⌉ ⌊c + A⌋, (((Finset.Icc ⌈x j - L⌉ ⌊x j + L⌋).image
        fun i => (i, j)).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc ⌈c - A⌉ ⌊c + A⌋, (2 * L + 1) := by
        refine Finset.sum_le_sum fun j _ => le_trans ?_ (hI (x j) L hL)
        exact_mod_cast Finset.card_image_le
    _ ≤ _ := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (hI c A hA) (by linarith)

private lemma close_of_steep {R δ x x' y : ℝ} (hδ : 0 ≤ δ) (hs : 0 ≤ x * x')
    (hx : y ^ 2 ≤ x ^ 2) (hx' : y ^ 2 ≤ x' ^ 2)
    (h : |Real.sqrt (x ^ 2 + y ^ 2) - R| ≤ δ) (h' : |Real.sqrt (x' ^ 2 + y ^ 2) - R| ≤ δ) :
    |x - x'| ≤ 6 * δ := by
  set u := Real.sqrt (x ^ 2 + y ^ 2)
  set v := Real.sqrt (x' ^ 2 + y ^ 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu : u ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hv : v ^ 2 = x' ^ 2 + y ^ 2 := Real.sq_sqrt (by positivity)
  have hd : |u - v| ≤ 2 * δ := by
    rw [abs_le] at *
    constructor <;> linarith [h.1, h.2, h'.1, h'.2]
  have hux : u ≤ 2 * |x| := abs_le_of_sq_le_sq' (by rw [mul_pow, sq_abs]; nlinarith) (by positivity) |>.2
  have hvx : v ≤ 2 * |x'| := abs_le_of_sq_le_sq' (by rw [mul_pow, sq_abs]; nlinarith) (by positivity) |>.2
  have hsum : |x + x'| = |x| + |x'| := by
    rcases le_total 0 x with h1 | h1 <;> rcases le_total 0 x' with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
    · have : x * x' = 0 := le_antisymm (mul_nonpos_of_nonneg_of_nonpos h1 h2) hs
      rcases mul_eq_zero.1 this with h | h <;> simp [h]
    · have : x * x' = 0 := le_antisymm (mul_nonpos_of_nonpos_of_nonneg h1 h2) hs
      rcases mul_eq_zero.1 this with h | h <;> simp [h]
    · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith)]; ring
  have hprod : |x - x'| * (|x| + |x'|) = |u - v| * (u + v) := by
    rw [← hsum, ← abs_mul, ← abs_of_nonneg (add_nonneg hu0 hv0), ← abs_mul]
    congr 1; nlinarith
  rcases (add_nonneg (abs_nonneg x) (abs_nonneg x')).eq_or_lt with h0 | h0
  · have h1 : x = 0 := abs_eq_zero.1 (by linarith [abs_nonneg x, abs_nonneg x'])
    have h2 : x' = 0 := abs_eq_zero.1 (by linarith [abs_nonneg x, abs_nonneg x'])
    rw [h1, h2]; simpa using hδ
  · have h1 : |x - x'| * (|x| + |x'|) ≤ (4 * δ) * (|x| + |x'|) := by
      rw [hprod]
      calc |u - v| * (u + v) ≤ (2 * δ) * (2 * |x| + 2 * |x'|) :=
            mul_le_mul hd (by linarith) (by linarith) (by linarith)
        _ = _ := by ring
    linarith [le_of_mul_le_mul_right h1 h0]

/-- The number of lattice points within `δ` of the circumference is `O_δ(R)`, with a constant that
does not depend on the centre. -/
theorem ncard_nearCircle_le {R δ : ℝ} (hR : 1 ≤ R) (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    (nearCircle R δ z).Finite ∧
      ((nearCircle R δ z).ncard : ℝ) ≤ 4 * (2 * δ + 3) * (12 * δ + 1) * R := by
  classical
  let S1 : Bool → Set (ℤ × ℤ) := fun s => {p | p ∈ nearCircle R δ z ∧
    ((p.2 : ℝ) - z.2) ^ 2 ≤ ((p.1 : ℝ) - z.1) ^ 2 ∧ (s = true ↔ 0 ≤ (p.1 : ℝ) - z.1)}
  let S2 : Bool → Set (ℤ × ℤ) := fun s => {p | p ∈ nearCircle R δ z ∧
    ((p.1 : ℝ) - z.1) ^ 2 ≤ ((p.2 : ℝ) - z.2) ^ 2 ∧ (s = true ↔ 0 ≤ (p.2 : ℝ) - z.2)}
  have hs : ∀ (s : Bool) (x y : ℝ), (s = true ↔ 0 ≤ x) → (s = true ↔ 0 ≤ y) → 0 ≤ x * y := by
    intro s x y h1 h2
    by_cases h : s = true
    · exact mul_nonneg (h1.1 h) (h2.1 h)
    · exact mul_nonneg_of_nonpos_of_nonpos (not_le.1 fun h' => h (h1.2 h')).le
        (not_le.1 fun h' => h (h2.2 h')).le
  have hb : ∀ p ∈ nearCircle R δ z, |(p.1 : ℝ) - z.1| ≤ R + δ ∧ |(p.2 : ℝ) - z.2| ≤ R + δ := by
    intro p hp
    have h1 := (abs_le.1 (show |_| ≤ δ from hp)).2
    constructor
    · exact (Real.abs_le_sqrt (y := ((p.1 : ℝ) - z.1) ^ 2 + ((p.2 : ℝ) - z.2) ^ 2)
        (by nlinarith [sq_nonneg ((p.2 : ℝ) - z.2)])).trans (by linarith)
    · exact (Real.abs_le_sqrt (y := ((p.1 : ℝ) - z.1) ^ 2 + ((p.2 : ℝ) - z.2) ^ 2)
        (by nlinarith [sq_nonneg ((p.1 : ℝ) - z.1)])).trans (by linarith)
  have h1 : ∀ s, (S1 s).Finite ∧ ((S1 s).ncard : ℝ) ≤ (2 * (R + δ) + 1) * (2 * (6 * δ) + 1) := by
    intro s
    refine ncard_le_of_fibres (c := z.2) (by linarith) (by linarith) (fun p hp => (hb p hp.1).2) ?_
    intro p hp q hq hpq
    have h3 := hp.1; have h4 := hq.1; have h5 := hp.2.1; have h6 := hq.2.1
    simp only [nearCircle, Set.mem_ofPred_eq, ← hpq] at h3 h4 h5 h6
    have := close_of_steep hδ (hs s _ _ hp.2.2 hq.2.2) h5 h6 h3 h4
    rwa [sub_sub_sub_cancel_right] at this
  have h2 : ∀ s, (S2 s).Finite ∧ ((S2 s).ncard : ℝ) ≤ (2 * (R + δ) + 1) * (2 * (6 * δ) + 1) := by
    intro s
    have := ncard_le_of_fibres (S := Prod.swap '' S2 s) (c := z.1) (A := R + δ) (L := 6 * δ)
      (by linarith) (by linarith) (by rintro _ ⟨p, hp, rfl⟩; exact (hb p hp.1).1) ?_
    · rw [Set.ncard_image_of_injective _ Prod.swap_injective] at this
      exact ⟨Set.Finite.of_finite_image this.1 Prod.swap_injective.injOn, this.2⟩
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpq
    simp only [Prod.fst_swap, Prod.snd_swap] at hpq ⊢
    have h3 := hp.1; have h4 := hq.1; have h5 := hp.2.1; have h6 := hq.2.1
    simp only [nearCircle, Set.mem_ofPred_eq, ← hpq] at h3 h4 h5 h6
    rw [add_comm] at h3 h4
    have := close_of_steep hδ (hs s _ _ hp.2.2 hq.2.2) h5 h6 h3 h4
    rwa [sub_sub_sub_cancel_right] at this
  have hsub : nearCircle R δ z ⊆ (S1 true ∪ S1 false) ∪ (S2 true ∪ S2 false) := by
    intro p hp
    rcases le_total (((p.2 : ℝ) - z.2) ^ 2) (((p.1 : ℝ) - z.1) ^ 2) with h | h
    · left
      by_cases h' : 0 ≤ (p.1 : ℝ) - z.1
      · exact Or.inl ⟨hp, h, by simpa using h'⟩
      · exact Or.inr ⟨hp, h, by simpa using h'⟩
    · right
      by_cases h' : 0 ≤ (p.2 : ℝ) - z.2
      · exact Or.inl ⟨hp, h, by simpa using h'⟩
      · exact Or.inr ⟨hp, h, by simpa using h'⟩
  have hfin := (((h1 true).1.union (h1 false).1).union ((h2 true).1.union (h2 false).1))
  refine ⟨hfin.subset hsub, ?_⟩
  have hc : (nearCircle R δ z).ncard ≤
      ((S1 true).ncard + (S1 false).ncard) + ((S2 true).ncard + (S2 false).ncard) :=
    (Set.ncard_le_ncard hsub hfin).trans ((Set.ncard_union_le _ _).trans
      (add_le_add (Set.ncard_union_le _ _) (Set.ncard_union_le _ _)))
  have hc' : ((nearCircle R δ z).ncard : ℝ) ≤
      (((S1 true).ncard : ℝ) + (S1 false).ncard) + ((S2 true).ncard + (S2 false).ncard) := by
    exact_mod_cast hc
  have h6 : (2 * (R + δ) + 1) * (2 * (6 * δ) + 1) ≤ (2 * δ + 3) * (12 * δ + 1) * R := by
    have : 2 * (R + δ) + 1 ≤ (2 * δ + 3) * R := by nlinarith
    nlinarith
  linarith [(h1 true).2, (h1 false).2, (h2 true).2, (h2 false).2]

/-- Section 2: a shift by at most `δ` alters at most `O_δ(R)` entries, a vanishing `O_δ(1/R)`
fraction of the `(2R + 1)²` box. The constant depends on `δ` alone. -/
theorem changed_entries_isBigO.{u} {δ : ℝ} (hδ : 0 ≤ δ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : Type u) [Field F] (R : ℕ), 1 ≤ R → ∀ z w : ℝ × ℝ,
      Real.sqrt ((z.1 - w.1) ^ 2 + (z.2 - w.2) ^ 2) ≤ δ →
      {p : ℤ × ℤ | disk F R z.1 z.2 p.1 p.2 ≠ disk F R w.1 w.2 p.1 p.2}.Finite ∧
      ({p : ℤ × ℤ | disk F R z.1 z.2 p.1 p.2 ≠ disk F R w.1 w.2 p.1 p.2}.ncard : ℝ) ≤ K * R ∧
      ({p : ℤ × ℤ | disk F R z.1 z.2 p.1 p.2 ≠ disk F R w.1 w.2 p.1 p.2}.ncard : ℝ) /
        (2 * R + 1) ^ 2 ≤ K / R := by
  refine ⟨4 * (2 * δ + 3) * (12 * δ + 1), by positivity, fun F _ R hR z w hzw => ?_⟩
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hsub := changed_subset_nearCircle F (by linarith : (0 : ℝ) ≤ R) hzw
  obtain ⟨h1, h2⟩ := ncard_nearCircle_le hR' hδ z
  have h3 : ({p : ℤ × ℤ | disk F R z.1 z.2 p.1 p.2 ≠ disk F R w.1 w.2 p.1 p.2}.ncard : ℝ) ≤
      4 * (2 * δ + 3) * (12 * δ + 1) * R :=
    le_trans (by exact_mod_cast Set.ncard_le_ncard hsub h1) h2
  refine ⟨h1.subset hsub, h3, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hK : 0 < 4 * (2 * δ + 3) * (12 * δ + 1) := by positivity
  calc _ ≤ (4 * (2 * δ + 3) * (12 * δ + 1) * R) * R := mul_le_mul_of_nonneg_right h3 (by linarith)
    _ = 4 * (2 * δ + 3) * (12 * δ + 1) * (R : ℝ) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) hK.le

end LatticeDisk
