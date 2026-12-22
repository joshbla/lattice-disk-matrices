import LatticeDisk.Radial.Defs
import LatticeDisk.Radial.OneRect

/-!
# Secant bounds for the circle on the folded grids

The geometric inputs of `thm:disk-reduction`: the row lengths of a reduced disk shape have no large
drop followed by a slow one, a slow drop forces a long row, and anti-diagonal matchings exist.
-/

namespace LatticeDisk.Radial

open Ferrers

variable {ρ a b : ℝ}

/-- `f(x_i) = √(ρ² - x_i²)`. -/
noncomputable def height (ρ a : ℝ) (i : ℕ) : ℝ := Real.sqrt (ρ ^ 2 - foldedDist a i ^ 2)

lemma lt_rowLen {i j : ℕ} :
    j < (shape ρ a b).rowLen i ↔ foldedDist a i ^ 2 + foldedDist b j ^ 2 ≤ ρ ^ 2 := by
  rw [← YoungDiagram.mem_iff_lt_rowLen, mem_shape]

lemma height_nonneg (ρ a : ℝ) (i : ℕ) : 0 ≤ height ρ a i := Real.sqrt_nonneg _

/-- A nonempty row lies under the circle. -/
lemma sq_le_of_row {i : ℕ} (h : 0 < (shape ρ a b).rowLen i) : foldedDist a i ^ 2 ≤ ρ ^ 2 := by
  have := lt_rowLen.1 h
  nlinarith [sq_nonneg (foldedDist b 0)]

lemma height_sq {i : ℕ} (h : 0 < (shape ρ a b).rowLen i) :
    height ρ a i ^ 2 = ρ ^ 2 - foldedDist a i ^ 2 :=
  Real.sq_sqrt (by linarith [sq_le_of_row h])

lemma le_height {i j : ℕ} (h : j < (shape ρ a b).rowLen i) : foldedDist b j ≤ height ρ a i := by
  refine Real.le_sqrt_of_sq_le ?_
  linarith [lt_rowLen.1 h]

lemma height_lt {i j : ℕ} (hi : 0 < (shape ρ a b).rowLen i) (h : (shape ρ a b).rowLen i ≤ j) :
    height ρ a i < foldedDist b j := by
  have h1 := mt lt_rowLen.2 (not_lt.2 h)
  have h2 := height_sq hi
  exact lt_of_pow_lt_pow_left₀ 2 (foldedDist_nonneg b j) (by linarith)

lemma row_pos {i : ℕ} (h : i < (shape ρ a b).colLen 0) : 0 < (shape ρ a b).rowLen i :=
  lt_colLen.1 h

/-- Difference of squares on the circle. -/
lemma height_mul {i j : ℕ} (hi : 0 < (shape ρ a b).rowLen i) (hj : 0 < (shape ρ a b).rowLen j) :
    (height ρ a i - height ρ a j) * (height ρ a i + height ρ a j) =
      (foldedDist a j - foldedDist a i) * (foldedDist a i + foldedDist a j) := by
  linear_combination height_sq hi - height_sq hj

lemma height_lt_height {i j : ℕ} (hij : i < j) (hj : j < (shape ρ a b).colLen 0) :
    height ρ a j < height ρ a i := by
  have h1 := height_sq (row_pos hj)
  have h2 := height_sq (row_pos (hij.trans hj))
  have h3 := pow_lt_pow_left₀ (foldedDist_strictMono a hij) (foldedDist_nonneg a i) two_ne_zero
  exact lt_of_pow_lt_pow_left₀ 2 (height_nonneg _ _ _) (by linarith)

/-- A slow drop: the secant slope is less than `h_y / h_x`. -/
lemma slow_secant {i p : ℕ} (hip : i < p) (hp : p < (shape ρ a b).colLen 0)
    (h : (shape ρ a b).rowLen i + 2 ≤ (shape ρ a b).rowLen p + (p - i)) :
    (foldedDist a i + foldedDist a p) * step a < (height ρ a i + height ρ a p) * step b := by
  set F := shape ρ a b
  have hi0 : 0 < F.rowLen i := row_pos (hip.trans hp)
  have hp0 : 0 < F.rowLen p := row_pos hp
  have h1 : height ρ a i < foldedDist b (F.rowLen i) := height_lt hi0 le_rfl
  have h2 : foldedDist b (F.rowLen p - 1) ≤ height ρ a p := le_height (b := b) (Nat.sub_lt hp0 one_pos)
  have h3 := gap_compare b a (F.rowLen p - 1) i (p - i - 1)
  rw [show i + (p - i - 1 + 1) = p by omega] at h3
  have h4 := (foldedDist_strictMono b).monotone
    (show F.rowLen i ≤ F.rowLen p - 1 + (p - i - 1) by omega)
  have h5 := height_mul (ρ := ρ) (a := a) hi0 hp0
  have hx := foldedDist_strictMono a hip
  have ha := step_pos a
  have hb := step_pos b
  have hS : 0 < height ρ a i + height ρ a p := by
    have := height_lt_height hip hp
    have := height_nonneg ρ a p
    linarith
  have h6 : (height ρ a i - height ρ a p) * step a < (foldedDist a p - foldedDist a i) * step b := by
    nlinarith
  have h7 := mul_lt_mul_of_pos_right h6 hS
  have h8 : (foldedDist a p - foldedDist a i) * ((foldedDist a i + foldedDist a p) * step a) <
      (foldedDist a p - foldedDist a i) * ((height ρ a i + height ρ a p) * step b) := by
    linear_combination h7 - step a * h5
  exact lt_of_mul_lt_mul_left h8 (by linarith)

/-- A fast drop: the secant slope is more than `h_y / h_x`. -/
lemma fast_secant {i p : ℕ} (hip : i < p) (hp : p < (shape ρ a b).colLen 0)
    (h : (shape ρ a b).rowLen p + (p - i) + 2 ≤ (shape ρ a b).rowLen i) :
    (height ρ a i + height ρ a p) * step b < (foldedDist a i + foldedDist a p) * step a := by
  set F := shape ρ a b
  have hi0 : 0 < F.rowLen i := row_pos (hip.trans hp)
  have hp0 : 0 < F.rowLen p := row_pos hp
  have h1 : height ρ a p < foldedDist b (F.rowLen p) := height_lt hp0 le_rfl
  have h2 : foldedDist b (F.rowLen i - 1) ≤ height ρ a i := le_height (b := b) (Nat.sub_lt hi0 one_pos)
  have h3 := gap_compare a b i (F.rowLen p) (p - i)
  rw [show i + (p - i) = p by omega] at h3
  have h4 := (foldedDist_strictMono b).monotone
    (show F.rowLen p + (p - i + 1) ≤ F.rowLen i - 1 by omega)
  have h5 := height_mul (ρ := ρ) (a := a) hi0 hp0
  have hx := foldedDist_strictMono a hip
  have ha := step_pos a
  have hb := step_pos b
  have hS : 0 < height ρ a i + height ρ a p := by
    have := height_lt_height hip hp
    have := height_nonneg ρ a p
    linarith
  have h6 : (foldedDist a p - foldedDist a i) * step b < (height ρ a i - height ρ a p) * step a := by
    nlinarith
  have h7 := mul_lt_mul_of_pos_right h6 hS
  have h8 : (foldedDist a p - foldedDist a i) * ((height ρ a i + height ρ a p) * step b) <
      (foldedDist a p - foldedDist a i) * ((foldedDist a i + foldedDist a p) * step a) := by
    linear_combination h7 + step a * h5
  exact lt_of_mul_lt_mul_left h8 (by linarith)

/-- Step 1 of `thm:disk-reduction`: concavity of the circle, for every real `ρ`. -/
theorem noFastSlow (ρ a b : ℝ) : NoFastSlow (shape ρ a b) := by
  intro s₁ s₂ s₃ h1 h2 h3 h4 h5
  have h6 := fast_secant h1 (h2.trans h3) h4
  have h7 := slow_secant h2 h3 h5
  have h8 := height_lt_height (h1.trans h2) h3
  have h9 := foldedDist_strictMono a (h1.trans h2)
  have ha := step_pos a
  have hb := step_pos b
  nlinarith

/-- The contradiction in Step 3: a row whose height is below `ρ - h_y i` is steep. -/
lemma steep (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) {i p w : ℕ} (hi : 1 ≤ i) (hip : i < p)
    (hp : p < (shape ρ a b).colLen 0)
    (h : (shape ρ a b).rowLen i + 2 ≤ (shape ρ a b).rowLen p + (p - i))
    (hw : (shape ρ a b).rowLen i ≤ w) (hwρ : foldedDist b w ≤ ρ - step b * i) : False := by
  have hi0 := row_pos (hip.trans hp)
  have h1 := slow_secant hip hp h
  have h2 := height_lt_height hip hp
  have h3 := foldedDist_strictMono a hip
  have h4 := height_lt hi0 hw
  have h5 := height_sq hi0
  have h6 := (foldedDist_bounds ha i).2
  have h7 := height_nonneg ρ a i
  have h8 := foldedDist_nonneg a i
  have hsa := step_pos a
  have hsb := step_pos b
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have h9 : foldedDist a i * step a < height ρ a i * step b := by nlinarith
  have h10 : height ρ a i < ρ - step b * i := by linarith
  have hc : 0 < step b * i := by positivity
  have h11 : 2 * (step b * i) * height ρ a i < foldedDist a i ^ 2 := by nlinarith
  have h12 : foldedDist a i ≤ 2 * (step a * i) := by nlinarith
  have h13 : foldedDist a i ^ 2 ≤ foldedDist a i * (2 * (step a * i)) := by nlinarith
  nlinarith

lemma foldedDist_last_le (hρ : 0 ≤ ρ) {j : ℕ} (h : j < numCols ρ a b) : foldedDist b j ≤ ρ := by
  have := lt_numCols.1 h
  exact le_of_sq_le_sq (by nlinarith [sq_nonneg (foldedDist a 0)]) hρ

/-- Step 3 for real radii. -/
lemma row_long_real (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hρ : 0 ≤ ρ) (i p : ℕ) (hip : i < p)
    (hp : p < (shape ρ a b).colLen 0)
    (h : (shape ρ a b).rowLen i + 2 ≤ (shape ρ a b).rowLen p + (p - i)) :
    (shape ρ a b).rowLen 0 ≤ (shape ρ a b).rowLen i + i + 1 := by
  by_contra hc
  have hi : 1 ≤ i := by
    by_contra h0
    obtain rfl : i = 0 := by omega
    omega
  obtain ⟨M, hM⟩ : ∃ M, M = (shape ρ a b).rowLen 0 := ⟨_, rfl⟩
  rw [← hM] at hc
  have h1 := foldedDist_last_le (a := a) (b := b) hρ (j := M - 1) (by unfold numCols; omega)
  have h2 := gap_ge b (M - 2 - i) i
  rw [show M - 2 - i + (i + 1) = M - 1 by omega] at h2
  exact steep ha hi hip hp h (w := M - 2 - i) (by omega) (by linarith)

/-- For integer radius, `y_{M-1-k} ≤ R - h_y k`. -/
lemma last_int {R : ℕ} (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) {k : ℕ} (hk : k < numCols R a b) :
    foldedDist b (numCols R a b - 1 - k) ≤ R - step b * k := by
  obtain ⟨M, hM⟩ : ∃ M, M = numCols R a b := ⟨_, rfl⟩
  have h1 := foldedDist_last_le (a := a) (b := b) (Nat.cast_nonneg R) (j := M - 1) (by omega)
  rw [← hM] at hk ⊢
  by_cases h : 0 < b ∧ b < 1 / 2
  · rw [step_half h]
    have h2 : M ≤ 2 * R := by
      by_contra hc
      have h3 := (foldedDist_strictMono b).monotone (show 2 * R ≤ M - 1 by omega)
      rw [foldedDist_half h (2 * R), sortedDist_even] at h3
      linarith [h.1]
    have h4 := (foldedDist_bounds hb (M - 1 - k)).2
    rw [step_half h] at h4
    have h5 : ((M - 1 - k : ℕ) : ℝ) + 1 + k = M := by
      exact_mod_cast (show M - 1 - k + 1 + k = M by omega)
    have h6 : (M : ℝ) ≤ 2 * R := by exact_mod_cast h2
    linarith
  · have h2 := foldedDist_gap_eq (a := b) (M - 1 - k) k (Or.inl (step_one h))
    rw [show M - 1 - k + k = M - 1 by omega] at h2
    linarith

/-- Step 3 for integer radii. -/
lemma row_long_int {R : ℕ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (i p : ℕ) (hip : i < p) (hp : p < (shape R a b).colLen 0)
    (h : (shape R a b).rowLen i + 2 ≤ (shape R a b).rowLen p + (p - i)) :
    (shape R a b).rowLen 0 ≤ (shape R a b).rowLen i + i + 0 := by
  by_contra hc
  have hi : 1 ≤ i := by
    by_contra h0
    obtain rfl : i = 0 := by omega
    omega
  have h2 := last_int (R := R) (a := a) hb (k := i) (by unfold numCols; omega)
  exact steep ha hi hip hp h (w := numCols R a b - 1 - i) (by unfold numCols; omega) h2

/-! ### Anti-diagonal matchings -/

lemma foldedDist_le_add (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (h : step a = 1) (k : ℕ) :
    foldedDist a k = k + a ∧ (a = 0 ∨ a = 1 / 2) := by
  have h' : ¬ (0 < a ∧ a < 1 / 2) := fun hc => by rw [step_half hc] at h; norm_num at h
  exact ⟨by rw [foldedDist_one h', abs_of_nonneg ha.1], eq_or_eq ha h'⟩

lemma step_cases (a : ℝ) : step a = 1 ∨ step a = 1 / 2 := by
  by_cases h : 0 < a ∧ a < 1 / 2
  · exact Or.inr (step_half h)
  · exact Or.inl (step_one h)

lemma step_half_pos (h : step a = 1 / 2) : 0 < a ∧ a < 1 / 2 := by
  by_contra hc; rw [step_one hc] at h; norm_num at h

lemma sq_add_sq_le {x y r : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x + y ≤ r) :
    x ^ 2 + y ^ 2 ≤ r ^ 2 := by nlinarith [mul_nonneg hx hy]

lemma antidiag_real (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hρ : 0 ≤ ρ) {n : ℕ} (hN : n ≤ numRows ρ a b) (hM : n ≤ numCols ρ a b) (t : ℕ)
    (ht : t < n - 2) : (t, n - 2 - 1 - t) ∈ shape ρ a b := by
  rw [mem_shape]
  refine sq_add_sq_le (foldedDist_nonneg _ _) (foldedDist_nonneg _ _) ?_
  have h1 := foldedDist_last_le (a := a) (b := b) hρ (j := n - 1) (by omega)
  have h2 := foldedDist_last_le (a := b) (b := a) hρ (j := n - 1)
    (by rw [← numRows_swap]; omega)
  have h3 := (foldedDist_bounds hb (n - 1)).1
  have h4 := (foldedDist_bounds ha (n - 1)).1
  have h5 := (foldedDist_bounds ha t).2
  have h6 := (foldedDist_bounds hb (n - 2 - 1 - t)).2
  have e1 : ((n - 1 : ℕ) : ℝ) = n - 1 := by rw [Nat.cast_sub (by omega)]; simp
  have e2 : ((n - 2 - 1 - t : ℕ) : ℝ) = n - 3 - t := by
    have : n - 2 - 1 - t + 3 + t = n := by omega
    have : ((n - 2 - 1 - t : ℕ) : ℝ) + 3 + t = n := by exact_mod_cast this
    linarith
  have e3 : (t : ℝ) + 3 ≤ n := by exact_mod_cast (show t + 3 ≤ n by omega)
  have e4 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [e1] at h3 h4
  rw [e2] at h6
  rcases step_cases a with h7 | h7 <;> rcases step_cases b with h8 | h8 <;>
    rw [h7] at h4 h5 <;> rw [h8] at h3 h6 <;> linarith

/-- For integer radius and `h_x = 1`, the box has at most `R` rows unless `a = b = 0`. -/
lemma numRows_le_int {R : ℕ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (h : step a = 1) (h0 : 0 < b) : numRows R a b ≤ R := by
  by_contra hc
  have h1 := lt_numRows.1 (not_le.1 hc)
  rw [(foldedDist_le_add ha h R).1, foldedDist_zero hb] at h1
  nlinarith [ha.1, (Nat.cast_nonneg R : (0 : ℝ) ≤ R)]

lemma numRows_le_two_mul {R : ℕ} (h : step a = 1 / 2) : numRows R a b ≤ 2 * R := by
  by_contra hc
  have h1 := lt_numRows.1 (not_le.1 hc)
  have h' := step_half_pos h
  rw [foldedDist_half h', sortedDist_even] at h1
  nlinarith [h'.1, (Nat.cast_nonneg R : (0 : ℝ) ≤ R), sq_nonneg (foldedDist b 0)]

lemma antidiag_int {R : ℕ} (hR : 1 ≤ R) (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) {n : ℕ} (hN : n ≤ numRows R a b) (hM : n ≤ numCols R a b)
    (t : ℕ) (ht : t < n) : (t, n - 1 - t) ∈ shape R a b := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h5 := (foldedDist_bounds ha t).2
  have h6 := (foldedDist_bounds hb (n - 1 - t)).2
  have e2 : ((n - 1 - t : ℕ) : ℝ) = n - 1 - t := by
    have : ((n - 1 - t : ℕ) : ℝ) + 1 + t = n := by
      exact_mod_cast (show n - 1 - t + 1 + t = n by omega)
    linarith
  have e3 : (t : ℝ) + 1 ≤ n := by exact_mod_cast ht
  have e4 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  rw [e2] at h6
  rw [mem_shape]
  have hsum : foldedDist a t + foldedDist b (n - 1 - t) ≤ R →
      foldedDist a t ^ 2 + foldedDist b (n - 1 - t) ^ 2 ≤ (R : ℝ) ^ 2 :=
    sq_add_sq_le (foldedDist_nonneg _ _) (foldedDist_nonneg _ _)
  rcases step_cases a with h7 | h7 <;> rcases step_cases b with h8 | h8
  · apply hsum
    obtain ⟨h9, h10⟩ := foldedDist_le_add ha h7 t
    obtain ⟨h11, h12⟩ := foldedDist_le_add hb h8 (n - 1 - t)
    rw [h9, h11, e2]
    by_cases hab : a = 0 ∧ b = 0
    · have h13 := foldedDist_last_le (a := a) (b := b) (Nat.cast_nonneg R) (j := n - 1) (by omega)
      rw [(foldedDist_le_add hb h8 (n - 1)).1, Nat.cast_sub (by omega)] at h13
      push_cast at h13
      linarith [hab.1, hab.2]
    · have h13 : n ≤ R := by
        rcases h12 with h12 | h12
        · have ha0 : 0 < a := by
            rcases h10 with h10 | h10
            · exact absurd ⟨h10, h12⟩ hab
            · rw [h10]; norm_num
          exact hM.trans (numRows_swap (R : ℝ) a b ▸ numRows_le_int hb ha h8 ha0)
        · exact hN.trans (numRows_le_int ha hb h7 (by rw [h12]; norm_num))
      have : (n : ℝ) ≤ R := by exact_mod_cast h13
      linarith [ha.2, hb.2]
  · apply hsum
    have h13 := hN.trans (numRows_le_int ha hb h7 (step_half_pos h8).1)
    have h14 : (n : ℝ) ≤ R := by exact_mod_cast h13
    rw [(foldedDist_le_add ha h7 t).1]
    rw [h8] at h6
    linarith [ha.2]
  · apply hsum
    have h13 := hM.trans (numRows_swap (R : ℝ) a b ▸ numRows_le_int hb ha h8 (step_half_pos h7).1)
    have h14 : (n : ℝ) ≤ R := by exact_mod_cast h13
    rw [(foldedDist_le_add hb h8 _).1, e2]
    rw [h7] at h5
    linarith [hb.2]
  · have h13 := hN.trans (numRows_le_two_mul h7)
    rw [h7] at h5
    rw [h8] at h6
    rcases h13.eq_or_lt with h14 | h14
    · rcases Nat.eq_zero_or_pos t with rfl | ht0
      · exact lt_numCols.1 (by omega)
      · by_cases ht1 : t = n - 1
        · rw [show n - 1 - t = 0 by omega]
          exact lt_numRows.1 (by omega)
        · have e5 : (1 : ℝ) ≤ t := by exact_mod_cast ht0
          have e6 : (t : ℝ) + 2 ≤ n := by exact_mod_cast (show t + 2 ≤ n by omega)
          have e7 : (n : ℝ) = 2 * R := by exact_mod_cast h14
          have e8 : (2 : ℝ) ≤ R := by exact_mod_cast (show 2 ≤ R by omega)
          have p1 := pow_le_pow_left₀ (foldedDist_nonneg a t) h5.le 2
          have p2 := pow_le_pow_left₀ (foldedDist_nonneg b (n - 1 - t)) h6.le 2
          rw [e7] at p2 e6
          nlinarith [mul_nonneg (sub_nonneg.2 e5) (sub_nonneg.2 e6)]
    · apply hsum
      have : (n : ℝ) + 1 ≤ 2 * R := by exact_mod_cast h14
      linarith

end LatticeDisk.Radial
