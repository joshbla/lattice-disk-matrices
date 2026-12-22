import LatticeDisk.Radial.Reduction

/-!
# Uniform-gap centres (`thm:radial-centres`(a))
-/

namespace LatticeDisk.Radial

open Ferrers

variable {ρ a b : ℝ}

/-- The three coordinates at which the folded distances have constant step. -/
def uniformCoord : Set ℝ := {0, 1 / 4, 1 / 2}

lemma uniform_mem (ha : a ∈ uniformCoord) : a ∈ Set.Icc (0 : ℝ) (1 / 2) := by
  rcases ha with rfl | rfl | rfl <;> constructor <;> norm_num

lemma uniform_gap (ha : a ∈ uniformCoord) (k : ℕ) :
    foldedDist a (k + 1) - foldedDist a k = step a := by
  have h1 : ∀ c : ℝ, ¬ (0 < c ∧ c < 1 / 2) → foldedDist c (k + 1) - foldedDist c k = step c := by
    intro c hc
    rw [foldedDist_one hc, foldedDist_one hc, step_one hc]; push_cast; ring
  rcases ha with rfl | rfl | rfl
  · exact h1 _ (by norm_num)
  · have h : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 := by norm_num
    rw [foldedDist_half h, foldedDist_half h, sortedDist_succ_sub, step_half h]
    split_ifs <;> norm_num
  · exact h1 _ (by norm_num)

/-- The chord slope in terms of the sums of coordinates. -/
lemma secant_sum {i p : ℕ} (hip : i < p) (hp : p < (shape ρ a b).colLen 0) :
    (0 < height ρ a i + height ρ a p) ∧
    ((foldedDist a p - foldedDist a i) * step b < (height ρ a i - height ρ a p) * step a →
      (height ρ a i + height ρ a p) * step b < (foldedDist a i + foldedDist a p) * step a) ∧
    ((height ρ a i - height ρ a p) * step a < (foldedDist a p - foldedDist a i) * step b →
      (foldedDist a i + foldedDist a p) * step a < (height ρ a i + height ρ a p) * step b) := by
  have h5 := height_mul (ρ := ρ) (a := a) (row_pos (hip.trans hp)) (row_pos hp)
  have hx := foldedDist_strictMono a hip
  have hS : 0 < height ρ a i + height ρ a p := by
    have := height_lt_height hip hp
    have := height_nonneg ρ a p
    linarith
  refine ⟨hS, fun h6 => ?_, fun h6 => ?_⟩
  · have h7 := mul_lt_mul_of_pos_right h6 hS
    have h8 : (foldedDist a p - foldedDist a i) * ((height ρ a i + height ρ a p) * step b) <
        (foldedDist a p - foldedDist a i) * ((foldedDist a i + foldedDist a p) * step a) := by
      linear_combination h7 + step a * h5
    exact lt_of_mul_lt_mul_left h8 (by linarith)
  · have h7 := mul_lt_mul_of_pos_right h6 hS
    have h8 : (foldedDist a p - foldedDist a i) * ((foldedDist a i + foldedDist a p) * step a) <
        (foldedDist a p - foldedDist a i) * ((height ρ a i + height ρ a p) * step b) := by
      linear_combination h7 - step a * h5
    exact lt_of_mul_lt_mul_left h8 (by linarith)

/-- **Theorem `thm:radial-centres`(a), zero surplus** at the nine uniform-gap centres, for every
real radius at which the disk is nonempty. -/
theorem delta_uniform (ha : a ∈ uniformCoord) (hb : b ∈ uniformCoord)
    (h0 : 0 < numRows ρ a b) : delta (shape ρ a b) = 0 := by
  rw [delta_eq_zero_iff h0]
  rintro ⟨p₁, p₂, h1, h2, h3, h4, h5⟩
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le' h1
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le' (h1.trans h2.le)
  simp only [drop, lam, Nat.add_sub_cancel] at h4 h5
  have hst : s < t := by omega
  have r1 := row_pos (show s < (shape ρ a b).colLen 0 by omega)
  have r2 := row_pos (show s + 1 < (shape ρ a b).colLen 0 by omega)
  have r3 := row_pos (show t < (shape ρ a b).colLen 0 by omega)
  have r4 := row_pos h3
  have ha' := step_pos a
  have hb' := step_pos b
  have f1 : foldedDist b ((shape ρ a b).rowLen s - 1) ≤ height ρ a s := le_height (b := b) (by omega)
  have f2 := height_lt r2 le_rfl
  have f3 := (foldedDist_strictMono b).monotone
    (show (shape ρ a b).rowLen (s + 1) + 1 ≤ (shape ρ a b).rowLen s - 1 by omega)
  have f4 := uniform_gap hb ((shape ρ a b).rowLen (s + 1))
  have g1 := height_lt r3 le_rfl
  have g2 : foldedDist b ((shape ρ a b).rowLen t - 1) ≤ height ρ a (t + 1) :=
    le_height (b := b) (by
      have := (shape ρ a b).rowLen_anti t (t + 1) (by omega)
      omega)
  have g3 := uniform_gap hb ((shape ρ a b).rowLen t - 1)
  rw [Nat.sub_add_cancel r3] at g3
  have k1 := (secant_sum (ρ := ρ) (a := a) (b := b) (show s < s + 1 by omega) (by omega)).2.1
    (by rw [uniform_gap ha]; nlinarith)
  have k2 := (secant_sum (ρ := ρ) (a := a) (b := b) (show t < t + 1 by omega) h3).2.2
    (by rw [uniform_gap ha]; nlinarith)
  have m1 := foldedDist_strictMono a hst
  have m2 := foldedDist_strictMono a (show s + 1 < t + 1 by omega)
  have m3 := height_lt_height (ρ := ρ) (a := a) (b := b) hst (by omega)
  have m4 := height_lt_height (ρ := ρ) (b := b) (show s + 1 < t + 1 by omega) h3
  nlinarith

lemma numRows_pos_of_sqrt (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hρ : Real.sqrt (a ^ 2 + b ^ 2) ≤ ρ) : 0 < numRows ρ a b :=
  (numRows_pos ha hb).2 ((Real.sqrt_le_left ((Real.sqrt_nonneg _).trans hρ)).1 hρ)

/-- **Theorem `thm:radial-centres`(a), generic rank** `min (N, M, r + m)` for every `m ≥ 0`. -/
theorem uniform_generic (ha : a ∈ uniformCoord) (hb : b ∈ uniformCoord)
    (hρ : Real.sqrt (a ^ 2 + b ^ 2) ≤ ρ) (m : ℕ) (L : Type*) [Field L]
    [Algebra (centreField a b) L] (K : Type*) [Field K] {r : ℕ} (hr : (disk K ρ a b).eRank = r) :
    delta (shape ρ a b) = 0 ∧
    IsGenericRank L m ρ a b (min (numRows ρ a b) (min (numCols ρ a b) (r + m))) := by
  have h0 := numRows_pos_of_sqrt (uniform_mem ha) (uniform_mem hb) hρ
  have hδ := delta_uniform ha hb h0
  refine ⟨hδ, ?_⟩
  have h1 := isGenericRank_kappa L (uniform_mem ha) (uniform_mem hb) m ρ
  have h2 := zero_surplus (hasSize_shape ρ a b) h0 hδ (d := m + 1) (by omega)
  rw [h2.1, h2.2] at h1
  rw [eRank_disk_eq_numLengths K (uniform_mem ha) (uniform_mem hb)] at hr
  have hr' : numLengths (shape ρ a b) = r := by exact_mod_cast hr
  rwa [hr', show r + (m + 1) - 1 = r + m by omega] at h1

/-! ### Integer radii: when the generic rank equals `r + m` -/

lemma one_not_half {a : ℝ} (h : a = 0 ∨ a = 1 / 2) : step a = 1 ∧ ∀ k, foldedDist a k = k + a := by
  have h' : ¬ (0 < a ∧ a < 1 / 2) := by rcases h with rfl | rfl <;> norm_num
  refine ⟨step_one h', fun k => ?_⟩
  rw [foldedDist_one h']
  rcases h with rfl | rfl <;> norm_num

lemma numRows_origin (R : ℕ) : numRows R 0 0 = R + 1 := by
  have h := (one_not_half (Or.inl rfl)).2
  refine eq_of_forall_lt_iff fun i => ?_
  rw [lt_numRows, h, h]
  simp only [add_zero, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  rw [sq_le_sq₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _), Nat.cast_le]
  omega

lemma numRows_one {R : ℕ} (hR : 1 ≤ R) (ha : a = 0 ∨ a = 1 / 2) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (h0 : 0 < a ∨ 0 < b) : numRows R a b = R := by
  have h := (one_not_half ha).2
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have ha' : 0 ≤ a ∧ a ≤ 1 / 2 := by rcases ha with rfl | rfl <;> norm_num
  apply le_antisymm
  · by_contra hc
    have h1 := lt_numRows.1 (not_le.1 hc)
    rw [h, foldedDist_zero hb] at h1
    rcases h0 with h0 | h0 <;> nlinarith [hb.1]
  · have h1 : R - 1 < numRows R a b := by
      rw [lt_numRows, h, foldedDist_zero hb, Nat.cast_sub hR]
      push_cast
      nlinarith [hb.1, hb.2]
    omega

lemma numRows_quarter {R : ℕ} (hR : 1 ≤ R) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    numRows R (1 / 4) b = 2 * R := by
  have h : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine le_antisymm (numRows_le_two_mul (step_half h)) ?_
  have h1 : 2 * R - 1 < numRows R (1 / 4) b := by
    rw [lt_numRows, foldedDist_half h, show 2 * R - 1 = 2 * (R - 1) + 1 by omega, sortedDist_odd,
      foldedDist_zero hb, Nat.cast_sub hR]
    push_cast
    nlinarith [hb.1, hb.2]
  omega

lemma floor_sqrt_two_ge (R : ℕ) : R ≤ ⌊Real.sqrt 2 * (R : ℝ)⌋₊ := by
  apply Nat.le_floor
  have h2 : (1 : ℝ) ≤ Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
  nlinarith [(Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

/-- `r + m ≤ min (N, M)` is what makes the generic rank uncapped. -/
lemma uncapped_iff {N M r m : ℕ} : min N (min M (r + m)) = r + m ↔ r + m ≤ min N M := by omega

/-- At `(0, 0)`: `min (N, M, r + m) = r + m` iff `m ≤ ⌊√2 R⌋ - R`. -/
theorem uncapped_origin {R : ℕ} (hR : 1 ≤ R) (K : Type*) [Field K] {r : ℕ}
    (hr : (disk K R 0 0).eRank = r) (m : ℕ) :
    min (numRows R 0 0) (min (numCols R 0 0) (r + m)) = r + m ↔
      (m : ℤ) ≤ ⌊Real.sqrt 2 * (R : ℝ)⌋₊ - R := by
  rw [eRank_disk_origin K hR] at hr
  have hr' : 2 * R + 1 - ⌊Real.sqrt 2 * (R : ℝ)⌋₊ = r := by exact_mod_cast hr
  have h1 := floor_sqrt_two_mul_eq (R := R)
  have h2 := floor_sqrt_eight_mul_lt_three_mul hR
  rw [uncapped_iff, ← numRows_swap, numRows_origin]
  omega

/-- At `(1/2, 1/2)`: the same criterion. -/
theorem uncapped_half {R : ℕ} (hR : 1 ≤ R) (K : Type*) [Field K] {r : ℕ}
    (hr : (disk K R (1 / 2) (1 / 2)).eRank = r) (m : ℕ) :
    min (numRows R (1 / 2) (1 / 2)) (min (numCols R (1 / 2) (1 / 2)) (r + m)) = r + m ↔
      (m : ℤ) ≤ ⌊Real.sqrt 2 * (R : ℝ)⌋₊ - R := by
  rw [eRank_disk_half K hR] at hr
  have hr' : 2 * R - ⌊Real.sqrt 2 * (R : ℝ)⌋₊ = r := by exact_mod_cast hr
  have h1 := floor_sqrt_two_mul_eq (R := R)
  have h2 := floor_sqrt_eight_mul_lt_three_mul hR
  rw [uncapped_iff, ← numRows_swap,
    numRows_one hR (Or.inr rfl) ⟨by norm_num, le_rfl⟩ (Or.inl (by norm_num))]
  omega

/-- At `(0, 1/2)`: `m ≤ round(√2 R) - R`. -/
theorem uncapped_zero_half {R : ℕ} (hR : 1 ≤ R) (K : Type*) [Field K] {r : ℕ}
    (hr : (disk K R 0 (1 / 2)).eRank = r) (m : ℕ) :
    min (numRows R 0 (1 / 2)) (min (numCols R 0 (1 / 2)) (r + m)) = r + m ↔
      (m : ℤ) ≤ round (Real.sqrt 2 * (R : ℝ)) - R := by
  rw [eRank_disk_zero_half_round K hR] at hr
  have hr' : 2 * R - (round (Real.sqrt 2 * (R : ℝ))).toNat = r := by exact_mod_cast hr
  have h1 := round_sqrt_two_mul_eq hR
  have h2 := floor_sqrt_eight_mul_lt_three_mul hR
  rw [uncapped_iff, ← numRows_swap,
    numRows_one hR (Or.inr rfl) ⟨le_rfl, by norm_num⟩ (Or.inl (by norm_num)),
    numRows_one hR (Or.inl rfl) ⟨by norm_num, le_rfl⟩ (Or.inr (by norm_num))]
  omega

/-- At `(1/4, 1/4)`: `m ≤ ⌊√8 R⌋ - 2 R`. -/
theorem uncapped_quarter {R : ℕ} (hR : 1 ≤ R) (K : Type*) [Field K] {r : ℕ}
    (hr : (disk K R (1 / 4) (1 / 4)).eRank = r) (m : ℕ) :
    min (numRows R (1 / 4) (1 / 4)) (min (numCols R (1 / 4) (1 / 4)) (r + m)) = r + m ↔
      (m : ℤ) ≤ ⌊Real.sqrt 8 * (R : ℝ)⌋₊ - 2 * R := by
  rw [eRank_disk_quarter K hR] at hr
  have hr' : 4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ = r := by exact_mod_cast hr
  have h2 := floor_sqrt_eight_mul_lt_three_mul hR
  rw [uncapped_iff, ← numRows_swap, numRows_quarter hR ⟨by norm_num, by norm_num⟩]
  omega

lemma two_add_le_Pmax {ρ a b : ℝ} {i j : ℕ} (h : (i, j) ∈ shape ρ a b) :
    i + j + 2 ≤ Pmax (shape ρ a b) := by
  have h1 := YoungDiagram.mem_iff_lt_rowLen.1 h
  have h2 := le_Pmax (F := shape ρ a b) (p := i + 1) (by omega) (lt_of_mem h).1
  simp only [lam, Nat.add_sub_cancel] at h2
  omega

/-- At `(a, 1/4)` with `a ∈ {0, 1/2}`: `m ≤ R - r`, and `R - r > (√5 - 2) R - 2`. -/
theorem uncapped_mixed {R : ℕ} (hR : 1 ≤ R) (ha : a = 0 ∨ a = 1 / 2) (K : Type*) [Field K] {r : ℕ}
    (hr : (disk K R a (1 / 4)).eRank = r) :
    (∀ m : ℕ, min (numRows R a (1 / 4)) (min (numCols R a (1 / 4)) (r + m)) = r + m ↔
      (m : ℤ) ≤ R - r) ∧ (Real.sqrt 5 - 2) * R - 2 < R - r := by
  have ha' : a ∈ uniformCoord := by rcases ha with rfl | rfl <;> simp [uniformCoord]
  have hq : (1 / 4 : ℝ) ∈ uniformCoord := by simp [uniformCoord]
  have hN : numRows R a (1 / 4) = R :=
    numRows_one hR ha ⟨by norm_num, by norm_num⟩ (Or.inr (by norm_num))
  have hM : numCols R a (1 / 4) = 2 * R := by
    rw [← numRows_swap, numRows_quarter hR (uniform_mem ha')]
  have h0 : 0 < numRows R a (1 / 4) := by omega
  have hδ := delta_uniform ha' hq h0
  rw [eRank_disk_eq_numLengths K (uniform_mem ha') (uniform_mem hq)] at hr
  have hr' : numLengths (shape R a (1 / 4)) = r := by exact_mod_cast hr
  have hB := Pmax_add_B (shape R a (1 / 4))
  have hN' : (shape R a (1 / 4)).colLen 0 = R := hN
  have hM' : (shape R a (1 / 4)).rowLen 0 = 2 * R := hM
  rw [hN', hM'] at hB
  unfold delta at hδ
  rw [hr'] at hδ
  refine ⟨fun m => by rw [uncapped_iff, hN, hM]; omega, ?_⟩
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5p : 0 < Real.sqrt 5 := Real.sqrt_pos.2 (by norm_num)
  have hBr : (Pmax (shape R a (1 / 4)) : ℝ) + r = 3 * R + 1 := by
    have : Pmax (shape R a (1 / 4)) + r = 3 * R + 1 := by omega
    exact_mod_cast this
  suffices hP : Real.sqrt 5 * R - 1 < Pmax (shape R a (1 / 4)) by nlinarith
  have hquart : (0 : ℝ) < 1 / 4 ∧ (1 / 4 : ℝ) < 1 / 2 := by norm_num
  have hy : ∀ j : ℕ, foldedDist (1 / 4) j = j / 2 + 1 / 4 := by
    intro j; rw [foldedDist_half hquart]; unfold sortedDist; ring
  have hx := (one_not_half ha).2
  have ha01 : 0 ≤ a ∧ a ≤ 1 / 2 := uniform_mem ha'
  -- the scale `c = R / √5`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = R / Real.sqrt 5 := ⟨_, rfl⟩
  have hc5 : Real.sqrt 5 * R = 5 * c := by rw [hc]; field_simp; nlinarith
  have hcR : 5 * c ^ 2 = (R : ℝ) ^ 2 := by rw [hc, div_pow, h5]; ring
  have hc0 : 0 < c := by rw [hc]; positivity
  rw [hc5]
  by_cases hcase : 1 / 2 ≤ c ∨ a = 0
  · have hac : a ≤ c := by rcases hcase with h | h <;> linarith
    have h45 : 2 / 5 ≤ c := by nlinarith
    obtain ⟨i, hi⟩ : ∃ i, i = ⌊c - a⌋₊ := ⟨_, rfl⟩
    obtain ⟨j, hj⟩ : ∃ j, j = ⌊4 * c - 1 / 2⌋₊ := ⟨_, rfl⟩
    have i1 : (i : ℝ) ≤ c - a := hi ▸ Nat.floor_le (by linarith)
    have i2 : c - a < i + 1 := hi ▸ Nat.lt_floor_add_one _
    have j1 : (j : ℝ) ≤ 4 * c - 1 / 2 := hj ▸ Nat.floor_le (by linarith)
    have j2 : 4 * c - 1 / 2 < j + 1 := hj ▸ Nat.lt_floor_add_one _
    have hmem : (i, j) ∈ shape R a (1 / 4) := by
      rw [mem_shape, hx, hy]
      have p1 := pow_le_pow_left₀ (add_nonneg (Nat.cast_nonneg i) ha01.1) (show i + a ≤ c by linarith) 2
      have p2 := pow_le_pow_left₀ (show (0 : ℝ) ≤ j / 2 + 1 / 4 by positivity)
        (show (j : ℝ) / 2 + 1 / 4 ≤ 2 * c by linarith) 2
      nlinarith
    have h6 : (i : ℝ) + j + 2 ≤ Pmax (shape R a (1 / 4)) := by exact_mod_cast two_add_le_Pmax hmem
    linarith [ha01.2]
  · push Not at hcase
    have ha2 : a = 1 / 2 := ha.resolve_left hcase.2
    have hmem : (0, 1) ∈ shape R a (1 / 4) := by
      rw [mem_shape, hx, hy, ha2]; norm_num; nlinarith
    have h6 : (3 : ℝ) ≤ Pmax (shape R a (1 / 4)) := by exact_mod_cast two_add_le_Pmax hmem
    linarith [hcase.1]

end LatticeDisk.Radial
