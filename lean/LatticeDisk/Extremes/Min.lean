import LatticeDisk.Symmetry
import LatticeDisk.Extremes.SpecialCentres

/-!
# Global minimum rank over all translations (`thm:min`)

Proves `thm:min`: for every integer `R ≥ 1` and every field `F`,
`min_{(a, b) ∈ ℝ²} rank_F D_R(a, b) = rank_F D_R(0, 1/2) = 2R - round(√2 R) = 2R - ⌈m/2⌉`,
where `m = ⌊√8 R⌋`.
-/

namespace LatticeDisk

section MinRank

/-- Elementary algebraic replacement for MVT on the steep part of the quarter circle:
for `x > R / √2` with `0 ≤ x` and `x + 1 ≤ R`, we have `√(R² - x²) - √(R² - (x + 1)²) > 1`. -/
private lemma quarter_circle_steep_drop {R x : ℝ} (hR : 0 ≤ R) (hx0 : 0 ≤ x)
    (hx_diag : R / Real.sqrt 2 < x) (hx1 : x + 1 ≤ R) :
    Real.sqrt (R ^ 2 - (x + 1) ^ 2) + 1 < Real.sqrt (R ^ 2 - x ^ 2) := by
  have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hdiag_sq : R ^ 2 < 2 * x ^ 2 := by
    have h1 : R < x * Real.sqrt 2 := (div_lt_iff₀ h2pos).1 hx_diag
    have hsq : R ^ 2 < (x * Real.sqrt 2) ^ 2 := by nlinarith
    rw [mul_pow, Real.sq_sqrt (by norm_num)] at hsq
    linarith
  set u := Real.sqrt (R ^ 2 - x ^ 2)
  set v := Real.sqrt (R ^ 2 - (x + 1) ^ 2)
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hv0 : 0 ≤ v := Real.sqrt_nonneg _
  have hu2 : u ^ 2 = R ^ 2 - x ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv2 : v ^ 2 = R ^ 2 - (x + 1) ^ 2 := Real.sq_sqrt (by nlinarith)
  have hv_lt_x : v < x := by
    have : v ^ 2 < x ^ 2 := by nlinarith
    nlinarith
  have hsq : (v + 1) ^ 2 < u ^ 2 := by nlinarith
  nlinarith

private lemma diag_overshoot_gt {R d δx δy : ℝ} (hd_sq : d ^ 2 = R ^ 2 / 2)
    (hd_pos : 0 < d) (hδx : 0 < δx) (hsum : 1 ≤ δx + δy) :
    R ^ 2 < (d + δx) ^ 2 + (d - (1 - δy)) ^ 2 := by
  have hexp : (d + δx) ^ 2 + (d - (1 - δy)) ^ 2 =
      R ^ 2 + 2 * d * (δx + δy - 1) + δx ^ 2 + (1 - δy) ^ 2 := by
    linear_combination 2 * hd_sq
  have h1 : 0 ≤ 2 * d * (δx + δy - 1) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (1 - δy) ^ 2 := sq_nonneg _
  have h3 : 0 < δx ^ 2 := sq_pos_of_pos hδx
  linarith

private lemma sq_add_sq_le_of_le_diag {R d x y : ℝ} (hd_sq : d ^ 2 = R ^ 2 / 2)
    (hx0 : 0 ≤ x) (hx : x ≤ d) (hy0 : 0 ≤ y) (hy : y ≤ d) :
    x ^ 2 + y ^ 2 ≤ R ^ 2 := by
  have h1 : x ^ 2 ≤ d ^ 2 := by nlinarith
  have h2 : y ^ 2 ≤ d ^ 2 := by nlinarith
  linarith

private lemma sq_add_sq_mono_left {x₁ x₂ y₁ y₂ R : ℝ}
    (hx0 : 0 ≤ x₁) (hx : x₁ ≤ x₂) (hy0 : 0 ≤ y₁) (hy : y₁ ≤ y₂)
    (h : x₂ ^ 2 + y₂ ^ 2 ≤ R ^ 2) : x₁ ^ 2 + y₁ ^ 2 ≤ R ^ 2 := by
  nlinarith

private lemma min_final_ineq {R a b d δx δy χ m N : ℝ}
    (hcount : (R + (1 - a) - d - δx) + (R + b - d - δy) + χ ≤ N)
    (hη : δx + δy - χ ≤ 1) (ha1 : a ≤ 1 / 2) (hb0 : 0 ≤ b)
    (h2d_lt : 2 * d < (m + 1) / 2) :
    2 * R - m / 2 - 1 < N := by
  linarith

private lemma ncard_ge_of_disjoint_finsets {α : Type*} {s : Set α} (hs : s.Finite)
    {A B : Finset α} (hA : (A : Set α) ⊆ s) (hB : (B : Set α) ⊆ s) (hdisj : Disjoint A B) :
    A.card + B.card ≤ s.ncard := by
  classical
  have hsub : ((A ∪ B : Finset α) : Set α) ⊆ s := by
    intro x hx
    rcases Finset.mem_union.1 (Finset.mem_coe.1 hx) with h | h
    · exact hA (Finset.mem_coe.2 h)
    · exact hB (Finset.mem_coe.2 h)
  have hle := Set.ncard_le_ncard hsub hs
  rw [Set.ncard_coe_finset, Finset.card_union_of_disjoint hdisj] at hle
  exact hle

private lemma ncard_ge_insert_of_disjoint_finsets {α : Type*} {s : Set α} (hs : s.Finite)
    {A B : Finset α} (hA : (A : Set α) ⊆ s) (hB : (B : Set α) ⊆ s) (hdisj : Disjoint A B)
    {p : α} (hp : p ∈ s) (hpA : p ∉ A) (hpB : p ∉ B) :
    A.card + B.card + 1 ≤ s.ncard := by
  classical
  have hsub : ((insert p (A ∪ B) : Finset α) : Set α) ⊆ s := by
    intro x hx
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_union] at hx
    rcases hx with rfl | h | h
    · exact hp
    · exact hA (Finset.mem_coe.2 h)
    · exact hB (Finset.mem_coe.2 h)
  have hle := Set.ncard_le_ncard hsub hs
  rw [Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [hpA, hpB]),
    Finset.card_union_of_disjoint hdisj] at hle
  omega

/-- Lower bound for `thm:min` on the triangle `0 ≤ b ≤ a ≤ 1/2`. -/
lemma ncard_corners_ge_zero_half_of_triangle {R : ℕ} (hR : 1 ≤ R) {a b : ℝ}
    (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a ≤ 1 / 2) :
    2 * R - (⌊Real.sqrt 8 * (R : ℝ)⌋₊ + 1) / 2 ≤ (corners (R : ℝ) a b).ncard := by
  classical
  set m := ⌊Real.sqrt 8 * (R : ℝ)⌋₊
  by_cases hR1 : R = 1
  · subst hR1
    have hm2 : m = 2 := by
      have hlo : (2 : ℝ) ≤ Real.sqrt 8 * (1 : ℝ) := by
        rw [mul_one, show (2 : ℝ) = Real.sqrt 4 by norm_num]
        exact Real.sqrt_le_sqrt (by norm_num)
      have hhi : Real.sqrt 8 * (1 : ℝ) < 3 := by
        rw [mul_one, show (3 : ℝ) = Real.sqrt 9 by norm_num]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      exact le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 (by push_cast; exact hhi)))
        (Nat.le_floor (by push_cast; exact hlo))
    rw [hm2, Nat.cast_one]
    have h00 : (0, 0) ∈ support (1 : ℝ) a b := by
      simp only [support, Set.mem_ofPred_eq, Int.cast_zero, zero_sub, neg_sq]
      nlinarith
    obtain ⟨p, hp, _⟩ := exists_corner_of_mem h00
    have hpos : 0 < (corners (1 : ℝ) a b).ncard :=
      (Set.ncard_pos (finite_corners (1 : ℝ) a b)).2 ⟨p, hp⟩
    omega
  · have hR2 : 2 ≤ R := by omega
    have hR2' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := by linarith
    have h2pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have h2sq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    set d : ℝ := (R : ℝ) / Real.sqrt 2
    have hd_sq : d ^ 2 = (R : ℝ) ^ 2 / 2 := by
      simp only [d, div_pow, h2sq]
    have hd_gt1 : 1 < d := by
      have hsq : (1 : ℝ) ^ 2 < d ^ 2 := by rw [hd_sq]; nlinarith
      nlinarith [show 0 ≤ d by positivity]
    have hd_lt_R : d < (R : ℝ) := by
      have hsq : d ^ 2 < (R : ℝ) ^ 2 := by rw [hd_sq]; nlinarith
      nlinarith [show 0 ≤ d by positivity]
    set a' : ℝ := 1 - a
    have ha'_lo : 1 / 2 ≤ a' := by linarith
    have ha'_hi : a' ≤ 1 := by linarith
    have hx_top_mem : (((R - 1 : ℕ) : ℝ) + a') ^ 2 + b ^ 2 ≤ (R : ℝ) ^ 2 := by
      have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
      rw [hcast]
      have : ((R : ℝ) - 1 + a') ^ 2 + b ^ 2 = (R : ℝ) ^ 2 - 2 * (R : ℝ) * a + a ^ 2 + b ^ 2 := by
        simp only [a']; ring
      nlinarith
    have hy_top_mem : a ^ 2 + (((R - 1 : ℕ) : ℝ) + b) ^ 2 ≤ (R : ℝ) ^ 2 := by
      have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
      rw [hcast]; nlinarith
    -- Folded distance membership for the three unit-spaced sublattices
    have hXm_mem : ∀ k : ℕ, (k : ℝ) + a' ∈ folded a := fun k => by
      refine ⟨(k : ℤ) + 1, ?_⟩
      push_cast
      rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      simp only [a']; ring
    have hYp_mem : ∀ l : ℕ, (l : ℝ) + b ∈ folded b := fun l => by
      refine ⟨-(l : ℤ), ?_⟩
      dsimp only
      rw [Int.cast_neg, Int.cast_natCast, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) l])]
      ring
    have hXp_mem : ∀ k : ℕ, (k : ℝ) + a ∈ folded a := fun k => by
      refine ⟨-(k : ℤ), ?_⟩
      dsimp only
      rw [Int.cast_neg, Int.cast_natCast, abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) k])]
      ring
    -- Split X_a^- and Y_b^+ at the 45° diagonal d = R / √2
    set k0 : ℕ := ⌊d - a'⌋₊ + 1
    set l0 : ℕ := ⌊d - b⌋₊ + 1
    have hk0_ge1 : 1 ≤ k0 := by omega
    have hl0_ge1 : 1 ≤ l0 := by omega
    set x0 : ℝ := (k0 : ℝ) + a'
    set xm1 : ℝ := ((k0 - 1 : ℕ) : ℝ) + a'
    set δx : ℝ := x0 - d
    set y0 : ℝ := (l0 : ℝ) + b
    set ym1 : ℝ := ((l0 - 1 : ℕ) : ℝ) + b
    set δy : ℝ := y0 - d
    have hxm1_eq : xm1 = x0 - 1 := by
      simp only [xm1, x0, k0, Nat.add_sub_cancel]; push_cast; ring
    have hym1_eq : ym1 = y0 - 1 := by
      simp only [ym1, y0, l0, Nat.add_sub_cancel]; push_cast; ring
    have hxm1_le : xm1 ≤ d := by
      have : ((k0 - 1 : ℕ) : ℝ) ≤ d - a' := by
        simp only [k0, Nat.add_sub_cancel]
        exact Nat.floor_le (by linarith)
      linarith
    have hx0_gt : d < x0 := by
      have : d - a' < (k0 : ℝ) := by
        simp only [k0]; push_cast; exact Nat.lt_floor_add_one (d - a')
      linarith
    have hym1_le : ym1 ≤ d := by
      have : ((l0 - 1 : ℕ) : ℝ) ≤ d - b := by
        simp only [l0, Nat.add_sub_cancel]
        exact Nat.floor_le (by linarith)
      linarith
    have hy0_gt : d < y0 := by
      have : d - b < (l0 : ℝ) := by
        simp only [l0]; push_cast; exact Nat.lt_floor_add_one (d - b)
      linarith
    have hδx_pos : 0 < δx := by linarith
    have hδx_le1 : δx ≤ 1 := by linarith
    have hδy_pos : 0 < δy := by linarith
    have hδy_le1 : δy ≤ 1 := by linarith
    have hk0_le_R : k0 ≤ R := by
      have h1 : ((k0 - 1 : ℕ) : ℝ) < (R : ℝ) := by linarith
      have h2 : k0 - 1 < R := by exact_mod_cast h1
      omega
    have hl0_le_R : l0 ≤ R := by
      have h1 : ((l0 - 1 : ℕ) : ℝ) < (R : ℝ) := by linarith
      have h2 : l0 - 1 < R := by exact_mod_cast h1
      omega
    -- Construct steep-region family M_x for k ∈ [k0, R - 1]
    have hPhi_x_ex : ∀ k : ℕ, k ∈ Finset.Icc k0 (R - 1) →
        ∃ p ∈ corners (R : ℝ) a b,
          ∀ y ∈ folded b, ((k : ℝ) + a') ^ 2 + y ^ 2 ≤ (R : ℝ) ^ 2 ↔ y ≤ p.2 := by
      intro k hk
      have hk_hi : k ≤ R - 1 := (Finset.mem_Icc.1 hk).2
      have hk_hi' : (k : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hk_hi
      have hmem : ((k : ℤ) + 1, (0 : ℤ)) ∈ support (R : ℝ) a b := by
        rw [mem_support_iff]
        have hx_abs : |(((k : ℤ) + 1 : ℤ) : ℝ) - a| = (k : ℝ) + a' := by
          push_cast; rw [abs_of_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k, ha1])]; simp only [a']; ring
        have hy_abs : |((0 : ℤ) : ℝ) - b| = b := by simp [abs_of_nonneg hb0]
        rw [hx_abs, hy_abs]
        have h0 : 0 ≤ (k : ℝ) + a' := by linarith only [Nat.cast_nonneg (α := ℝ) k, ha'_lo]
        nlinarith only [hx_top_mem, hk_hi', h0]
      obtain ⟨p, hp, hiff⟩ := exists_corner_of_mem hmem
      refine ⟨p, hp, fun y hy => ?_⟩
      have hx_abs : |(((k : ℤ) + 1 : ℤ) : ℝ) - a| = (k : ℝ) + a' := by
        push_cast; rw [abs_of_nonneg (by linarith only [Nat.cast_nonneg (α := ℝ) k, ha1])]; simp only [a']; ring
      rw [← hx_abs]
      exact hiff y hy
    choose Φx hΦx_mem hΦx_iff using hPhi_x_ex
    -- Properties of M_x
    have hΦx_sq : ∀ k (hk : k ∈ Finset.Icc k0 (R - 1)),
        ((k : ℝ) + a') ^ 2 + (Φx k hk).2 ^ 2 ≤ (R : ℝ) ^ 2 := fun k hk =>
      (hΦx_iff k hk (Φx k hk).2 (hΦx_mem k hk).prop.2.1).2 le_rfl
    have hΦx_diag : ∀ k (hk : k ∈ Finset.Icc k0 (R - 1)),
        (Φx k hk).2 < d ∧ d < (Φx k hk).1 := by
      intro k hk
      have hk_lo : k0 ≤ k := (Finset.mem_Icc.1 hk).1
      have hkx : d < (k : ℝ) + a' := by
        have hkk : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
        linarith only [hkk, hx0_gt]
      have hsq := hΦx_sq k hk
      have hp2_lt : (Φx k hk).2 < d := by
        have hp2_0 : 0 ≤ (Φx k hk).2 := folded_nonneg (hΦx_mem k hk).prop.2.1
        have hd0 : 0 ≤ d := by positivity
        have hsq2 : (Φx k hk).2 ^ 2 < d ^ 2 := by nlinarith only [hsq, hkx, hd_sq, hd0]
        nlinarith only [hsq2, hp2_0, hd0]
      have hp1_ge : (k : ℝ) + a' ≤ (Φx k hk).1 := by
        by_contra! hlt
        have hq : ((k : ℝ) + a', (Φx k hk).2) ∈ quarterDisk (R : ℝ) a b :=
          ⟨hXm_mem k, (hΦx_mem k hk).prop.2.1, hsq⟩
        have heq := (hΦx_mem k hk).eq_of_le hq ⟨hlt.le, le_rfl⟩
        have hfst := congrArg Prod.fst heq
        dsimp only at hfst
        linarith only [hlt, hfst]
      exact ⟨hp2_lt, lt_of_lt_of_le hkx hp1_ge⟩
    have hΦx_anti : ∀ k₁ (hk₁ : k₁ ∈ Finset.Icc k0 (R - 1)) k₂ (hk₂ : k₂ ∈ Finset.Icc k0 (R - 1)),
        k₁ < k₂ → (Φx k₂ hk₂).2 < (Φx k₁ hk₁).2 := by
      intro k₁ hk₁ k₂ hk₂ hlt
      have hk1_lo : k0 ≤ k₁ := (Finset.mem_Icc.1 hk₁).1
      have hk2_hi : k₂ ≤ R - 1 := (Finset.mem_Icc.1 hk₂).2
      have hx1_gt : d < (k₁ : ℝ) + a' := by
        have hle : (k0 : ℝ) ≤ (k₁ : ℝ) := by exact_mod_cast hk1_lo
        linarith only [hle, hx0_gt]
      have hx1_1_le_x2 : (k₁ : ℝ) + a' + 1 ≤ (k₂ : ℝ) + a' := by
        have hle : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast hlt
        linarith only [hle]
      have hx2_le_top : (k₂ : ℝ) + a' ≤ ((R - 1 : ℕ) : ℝ) + a' := by
        have hle : (k₂ : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hk2_hi
        linarith only [hle]
      have hx1_1_le_R : (k₁ : ℝ) + a' + 1 ≤ (R : ℝ) := by
        have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
        linarith only [hx1_1_le_x2, hx2_le_top, hcast, ha'_hi]
      have hdrop := quarter_circle_steep_drop hR0
        (by linarith only [Nat.cast_nonneg (α := ℝ) k₁, ha'_lo]) hx1_gt hx1_1_le_R
      set u := Real.sqrt ((R : ℝ) ^ 2 - ((k₁ : ℝ) + a') ^ 2)
      set v := Real.sqrt ((R : ℝ) ^ 2 - (((k₁ : ℝ) + a') + 1) ^ 2)
      have hb_le_v : b ≤ v := by
        have h1 : b ^ 2 ≤ (R : ℝ) ^ 2 - (((k₁ : ℝ) + a') + 1) ^ 2 := by
          have h0 : 0 ≤ (k₁ : ℝ) + a' + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) k₁, ha'_lo]
          nlinarith only [hx_top_mem, hx1_1_le_x2, hx2_le_top, h0]
        rw [← Real.sqrt_sq hb0]
        exact Real.sqrt_le_sqrt h1
      set lu : ℕ := ⌊u - b⌋₊
      set yu : ℝ := (lu : ℝ) + b
      have hyu_mem : yu ∈ folded b := hYp_mem lu
      have hyu_le_u : yu ≤ u := by
        have hfl : (lu : ℝ) ≤ u - b := Nat.floor_le (by linarith only [hb_le_v, hdrop])
        linarith only [hfl]
      have hyu_gt : u - 1 < yu := by
        have hfl : u - b < (lu : ℝ) + 1 := Nat.lt_floor_add_one (u - b)
        linarith only [hfl]
      have hyu_le_p1 : yu ≤ (Φx k₁ hk₁).2 := by
        refine (hΦx_iff k₁ hk₁ yu hyu_mem).1 ?_
        have hx1_le_R : (k₁ : ℝ) + a' ≤ (R : ℝ) := by linarith only [hx1_1_le_R]
        have hx1_0 : 0 ≤ (k₁ : ℝ) + a' := by linarith only [Nat.cast_nonneg (α := ℝ) k₁, ha'_lo]
        have hu2 : u ^ 2 = (R : ℝ) ^ 2 - ((k₁ : ℝ) + a') ^ 2 :=
          Real.sq_sqrt (by nlinarith only [hx1_le_R, hx1_0])
        have hyu0 : 0 ≤ yu := by linarith only [Nat.cast_nonneg (α := ℝ) lu, hb0]
        nlinarith only [hu2, hyu_le_u, hyu0]
      have hp2_le_v : (Φx k₂ hk₂).2 ≤ v := by
        have hp2_0 : 0 ≤ (Φx k₂ hk₂).2 := folded_nonneg (hΦx_mem k₂ hk₂).prop.2.1
        have hsq2 := hΦx_sq k₂ hk₂
        have h1 : (Φx k₂ hk₂).2 ^ 2 ≤ (R : ℝ) ^ 2 - (((k₁ : ℝ) + a') + 1) ^ 2 := by
          have h0 : 0 ≤ (k₁ : ℝ) + a' + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) k₁, ha'_lo]
          nlinarith only [hsq2, hx1_1_le_x2, h0]
        rw [← Real.sqrt_sq hp2_0]
        exact Real.sqrt_le_sqrt h1
      linarith only [hdrop, hyu_gt, hyu_le_p1, hp2_le_v]
    -- Construct steep-region family M_y for l ∈ [l0, R - 1]
    have hPhi_y_ex : ∀ l : ℕ, l ∈ Finset.Icc l0 (R - 1) →
        ∃ p ∈ corners (R : ℝ) a b,
          ∀ x ∈ folded a, x ^ 2 + ((l : ℝ) + b) ^ 2 ≤ (R : ℝ) ^ 2 ↔ x ≤ p.1 := by
      intro l hl
      have hl_hi : l ≤ R - 1 := (Finset.mem_Icc.1 hl).2
      have hl_hi' : (l : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hl_hi
      have hmem : (-(l : ℤ), (0 : ℤ)) ∈ support (R : ℝ) b a := by
        rw [mem_support_iff]
        have hy_abs : |-(l : ℝ) - b| = (l : ℝ) + b := by
          rw [abs_of_nonpos (by linarith only [Nat.cast_nonneg (α := ℝ) l, hb0])]; ring
        have hx_abs : |(0 : ℝ) - a| = a := by simp [abs_of_nonneg (le_trans hb0 hba)]
        push_cast
        rw [hy_abs, hx_abs]
        have h0 : 0 ≤ (l : ℝ) + b := by linarith only [Nat.cast_nonneg (α := ℝ) l, hb0]
        nlinarith only [hy_top_mem, hl_hi', h0]
      obtain ⟨q, hq, hiff⟩ := exists_corner_of_mem hmem
      have hp : q.swap ∈ corners (R : ℝ) a b := by
        refine ⟨⟨hq.prop.2.1, hq.prop.1, by simpa [add_comm] using hq.prop.2.2⟩, fun r hr hle => ?_⟩
        have := hq.le_of_ge (y := r.swap) ⟨hr.2.1, hr.1, by simpa [add_comm] using hr.2.2⟩ ⟨hle.2, hle.1⟩
        exact ⟨this.2, this.1⟩
      refine ⟨q.swap, hp, fun x hx => ?_⟩
      have hy_abs : |-(l : ℝ) - b| = (l : ℝ) + b := by
        rw [abs_of_nonpos (by linarith only [Nat.cast_nonneg (α := ℝ) l, hb0])]; ring
      have hiff' := hiff x hx
      push_cast at hiff'
      rw [hy_abs, add_comm] at hiff'
      exact hiff'
    choose Φy hΦy_mem hΦy_iff using hPhi_y_ex
    have hΦy_sq : ∀ l (hl : l ∈ Finset.Icc l0 (R - 1)),
        (Φy l hl).1 ^ 2 + ((l : ℝ) + b) ^ 2 ≤ (R : ℝ) ^ 2 := fun l hl =>
      (hΦy_iff l hl (Φy l hl).1 (hΦy_mem l hl).prop.1).2 le_rfl
    have hΦy_diag : ∀ l (hl : l ∈ Finset.Icc l0 (R - 1)),
        (Φy l hl).1 < d ∧ d < (Φy l hl).2 := by
      intro l hl
      have hl_lo : l0 ≤ l := (Finset.mem_Icc.1 hl).1
      have hly : d < (l : ℝ) + b := by
        have hll : (l0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_lo
        linarith only [hll, hy0_gt]
      have hsq := hΦy_sq l hl
      have hp1_lt : (Φy l hl).1 < d := by
        have hp1_0 : 0 ≤ (Φy l hl).1 := folded_nonneg (hΦy_mem l hl).prop.1
        have hd0 : 0 ≤ d := by positivity
        have hsq1 : (Φy l hl).1 ^ 2 < d ^ 2 := by nlinarith only [hsq, hly, hd_sq, hd0]
        nlinarith only [hsq1, hp1_0, hd0]
      have hp2_ge : (l : ℝ) + b ≤ (Φy l hl).2 := by
        by_contra! hlt
        have hq : ((Φy l hl).1, (l : ℝ) + b) ∈ quarterDisk (R : ℝ) a b :=
          ⟨(hΦy_mem l hl).prop.1, hYp_mem l, hsq⟩
        have heq := (hΦy_mem l hl).eq_of_le hq ⟨le_rfl, hlt.le⟩
        have hsnd := congrArg Prod.snd heq
        dsimp only at hsnd
        linarith only [hlt, hsnd]
      exact ⟨hp1_lt, lt_of_lt_of_le hly hp2_ge⟩
    have hΦy_anti : ∀ l₁ (hl₁ : l₁ ∈ Finset.Icc l0 (R - 1)) l₂ (hl₂ : l₂ ∈ Finset.Icc l0 (R - 1)),
        l₁ < l₂ → (Φy l₂ hl₂).1 < (Φy l₁ hl₁).1 := by
      intro l₁ hl₁ l₂ hl₂ hlt
      have hl1_lo : l0 ≤ l₁ := (Finset.mem_Icc.1 hl₁).1
      have hl2_hi : l₂ ≤ R - 1 := (Finset.mem_Icc.1 hl₂).2
      have hy1_gt : d < (l₁ : ℝ) + b := by
        have hle : (l0 : ℝ) ≤ (l₁ : ℝ) := by exact_mod_cast hl1_lo
        linarith only [hle, hy0_gt]
      have hy1_1_le_y2 : (l₁ : ℝ) + b + 1 ≤ (l₂ : ℝ) + b := by
        have hle : (l₁ : ℝ) + 1 ≤ (l₂ : ℝ) := by exact_mod_cast hlt
        linarith only [hle]
      have hy2_le_top : (l₂ : ℝ) + b ≤ ((R - 1 : ℕ) : ℝ) + b := by
        have hle : (l₂ : ℝ) ≤ ((R - 1 : ℕ) : ℝ) := by exact_mod_cast hl2_hi
        linarith only [hle]
      have hy1_1_le_R : (l₁ : ℝ) + b + 1 ≤ (R : ℝ) := by
        have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
        linarith only [hy1_1_le_y2, hy2_le_top, hcast, hba, ha1]
      have hdrop := quarter_circle_steep_drop hR0
        (by linarith only [Nat.cast_nonneg (α := ℝ) l₁, hb0]) hy1_gt hy1_1_le_R
      set u := Real.sqrt ((R : ℝ) ^ 2 - ((l₁ : ℝ) + b) ^ 2)
      set v := Real.sqrt ((R : ℝ) ^ 2 - (((l₁ : ℝ) + b) + 1) ^ 2)
      have ha_le_v : a ≤ v := by
        have h1 : a ^ 2 ≤ (R : ℝ) ^ 2 - (((l₁ : ℝ) + b) + 1) ^ 2 := by
          have h0 : 0 ≤ (l₁ : ℝ) + b + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) l₁, hb0]
          nlinarith only [hy_top_mem, hy1_1_le_y2, hy2_le_top, h0]
        rw [← Real.sqrt_sq (le_trans hb0 hba)]
        exact Real.sqrt_le_sqrt h1
      set ku : ℕ := ⌊u - a⌋₊
      set xu : ℝ := (ku : ℝ) + a
      have hxu_mem : xu ∈ folded a := hXp_mem ku
      have hxu_le_u : xu ≤ u := by
        have hfl : (ku : ℝ) ≤ u - a := Nat.floor_le (by linarith only [ha_le_v, hdrop])
        linarith only [hfl]
      have hxu_gt : u - 1 < xu := by
        have hfl : u - a < (ku : ℝ) + 1 := Nat.lt_floor_add_one (u - a)
        linarith only [hfl]
      have hxu_le_p1 : xu ≤ (Φy l₁ hl₁).1 := by
        refine (hΦy_iff l₁ hl₁ xu hxu_mem).1 ?_
        have hy1_le_R : (l₁ : ℝ) + b ≤ (R : ℝ) := by linarith only [hy1_1_le_R]
        have hy1_0 : 0 ≤ (l₁ : ℝ) + b := by linarith only [Nat.cast_nonneg (α := ℝ) l₁, hb0]
        have hu2 : u ^ 2 = (R : ℝ) ^ 2 - ((l₁ : ℝ) + b) ^ 2 :=
          Real.sq_sqrt (by nlinarith only [hy1_le_R, hy1_0])
        have hxu0 : 0 ≤ xu := by linarith only [Nat.cast_nonneg (α := ℝ) ku, hb0, hba]
        nlinarith only [hu2, hxu_le_u, hxu0]
      have hp2_le_v : (Φy l₂ hl₂).1 ≤ v := by
        have hp2_0 : 0 ≤ (Φy l₂ hl₂).1 := folded_nonneg (hΦy_mem l₂ hl₂).prop.1
        have hsq2 := hΦy_sq l₂ hl₂
        have h1 : (Φy l₂ hl₂).1 ^ 2 ≤ (R : ℝ) ^ 2 - (((l₁ : ℝ) + b) + 1) ^ 2 := by
          have h0 : 0 ≤ (l₁ : ℝ) + b + 1 := by linarith only [Nat.cast_nonneg (α := ℝ) l₁, hb0]
          nlinarith only [hsq2, hy1_1_le_y2, h0]
        rw [← Real.sqrt_sq hp2_0]
        exact Real.sqrt_le_sqrt h1
      linarith only [hdrop, hxu_gt, hxu_le_p1, hp2_le_v]
    -- Package M_x and M_y as finite sets inside `corners R a b`
    let Ix := (Finset.Icc k0 (R - 1)).attach
    let Iy := (Finset.Icc l0 (R - 1)).attach
    let Mx : Finset (ℝ × ℝ) := Ix.image fun k => Φx k.1 k.2
    let My : Finset (ℝ × ℝ) := Iy.image fun l => Φy l.1 l.2
    have hMx_card : Mx.card = R - k0 := by
      rw [Finset.card_image_of_injective]
      · simp only [Ix, Finset.card_attach, Nat.card_Icc]; omega
      · intro ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩ heq
        ext
        rcases lt_trichotomy k₁ k₂ with h | h | h
        · exact absurd (congrArg Prod.snd heq) (ne_of_gt (hΦx_anti k₁ hk₁ k₂ hk₂ h))
        · exact h
        · exact absurd (congrArg Prod.snd heq) (ne_of_lt (hΦx_anti k₂ hk₂ k₁ hk₁ h))
    have hMy_card : My.card = R - l0 := by
      rw [Finset.card_image_of_injective]
      · simp only [Iy, Finset.card_attach, Nat.card_Icc]; omega
      · intro ⟨l₁, hl₁⟩ ⟨l₂, hl₂⟩ heq
        ext
        rcases lt_trichotomy l₁ l₂ with h | h | h
        · exact absurd (congrArg Prod.fst heq) (ne_of_gt (hΦy_anti l₁ hl₁ l₂ hl₂ h))
        · exact h
        · exact absurd (congrArg Prod.fst heq) (ne_of_lt (hΦy_anti l₂ hl₂ l₁ hl₁ h))
    have hMx_sub : (Mx : Set (ℝ × ℝ)) ⊆ corners (R : ℝ) a b := by
      rintro p hp
      obtain ⟨⟨k, hk⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
      exact hΦx_mem k hk
    have hMy_sub : (My : Set (ℝ × ℝ)) ⊆ corners (R : ℝ) a b := by
      rintro p hp
      obtain ⟨⟨l, hl⟩, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
      exact hΦy_mem l hl
    have hdisj : Disjoint Mx My := by
      rw [Finset.disjoint_left]
      intro p hpx hpy
      obtain ⟨⟨k, hk⟩, -, rfl⟩ := Finset.mem_image.1 hpx
      obtain ⟨⟨l, hl⟩, -, heq⟩ := Finset.mem_image.1 hpy
      have h1 := hΦx_diag k hk
      have h2 := hΦy_diag l hl
      rw [heq] at h2
      linarith only [h1.1, h2.2]
    -- Extra diagonal corner when δx + δy ≥ 1
    set χ : ℕ := if 1 ≤ δx + δy then 1 else 0
    have hcount : (R - k0) + (R - l0) + χ ≤ (corners (R : ℝ) a b).ncard := by
      by_cases hdiag : 1 ≤ δx + δy
      · simp only [χ, if_pos hdiag]
        have hpre : (xm1, ym1) ∈ quarterDisk (R : ℝ) a b := by
          refine ⟨hXm_mem (k0 - 1), hYp_mem (l0 - 1), ?_⟩
          exact sq_add_sq_le_of_le_diag hd_sq
            (by linarith only [Nat.cast_nonneg (α := ℝ) (k0 - 1), ha'_lo]) hxm1_le
            (by linarith only [Nat.cast_nonneg (α := ℝ) (l0 - 1), hb0]) hym1_le
        obtain ⟨pstar, hle, hpstar⟩ := (finite_quarterDisk (R : ℝ) a b).exists_le_maximal hpre
        have hnotMx : pstar ∉ Mx := by
          intro hmem
          obtain ⟨⟨k, hk⟩, -, heq⟩ := Finset.mem_image.1 hmem
          have hk_lo : k0 ≤ k := (Finset.mem_Icc.1 hk).1
          have hx0_le : x0 ≤ (k : ℝ) + a' := by
            have hk' : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_lo
            linarith only [hk']
          have hsq := hΦx_sq k hk
          rw [heq] at hsq
          have hle_R2 : x0 ^ 2 + ym1 ^ 2 ≤ (R : ℝ) ^ 2 :=
            sq_add_sq_mono_left (by linarith only [hx0_gt, hd_gt1]) hx0_le
              (by linarith only [Nat.cast_nonneg (α := ℝ) (l0 - 1), hb0]) hle.2 hsq
          have hx0_d : x0 = d + δx := by simp only [δx]; ring
          have hym1_d : ym1 = d - (1 - δy) := by rw [hym1_eq]; simp only [δy]; ring
          have hgt := diag_overshoot_gt hd_sq (by linarith only [hd_gt1]) hδx_pos hdiag
          rw [← hx0_d, ← hym1_d] at hgt
          exact not_lt_of_ge hle_R2 hgt
        have hnotMy : pstar ∉ My := by
          intro hmem
          obtain ⟨⟨l, hl⟩, -, heq⟩ := Finset.mem_image.1 hmem
          have hl_lo : l0 ≤ l := (Finset.mem_Icc.1 hl).1
          have hy0_le : y0 ≤ (l : ℝ) + b := by
            have hl' : (l0 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl_lo
            linarith only [hl']
          have hsq := hΦy_sq l hl
          rw [heq] at hsq
          have hle_R2 : xm1 ^ 2 + y0 ^ 2 ≤ (R : ℝ) ^ 2 :=
            sq_add_sq_mono_left (by linarith only [Nat.cast_nonneg (α := ℝ) (k0 - 1), ha'_lo]) hle.1
              (by linarith only [hy0_gt, hd_gt1]) hy0_le hsq
          have hy0_d : y0 = d + δy := by simp only [δy]; ring
          have hxm1_d : xm1 = d - (1 - δx) := by rw [hxm1_eq]; simp only [δx]; ring
          have hgt := diag_overshoot_gt (δx := δy) (δy := δx) hd_sq (by linarith only [hd_gt1]) hδy_pos (by linarith only [hdiag])
          rw [← hy0_d, ← hxm1_d, add_comm] at hgt
          exact not_lt_of_ge hle_R2 hgt
        have hle_nc := ncard_ge_insert_of_disjoint_finsets (finite_corners (R : ℝ) a b)
          hMx_sub hMy_sub hdisj hpstar hnotMx hnotMy
        rw [hMx_card, hMy_card] at hle_nc
        exact hle_nc
      · simp only [χ, if_neg hdiag, add_zero]
        have hle_nc := ncard_ge_of_disjoint_finsets (finite_corners (R : ℝ) a b)
          hMx_sub hMy_sub hdisj
        rw [hMx_card, hMy_card] at hle_nc
        exact hle_nc
    -- Final real inequality -> integer lower bound
    have hcount' : ((R - k0 : ℕ) : ℝ) + ((R - l0 : ℕ) : ℝ) + (χ : ℝ) ≤
        ((corners (R : ℝ) a b).ncard : ℝ) := by exact_mod_cast hcount
    have hNx_real : ((R - k0 : ℕ) : ℝ) = (R : ℝ) + (1 - a) - d - δx := by
      rw [Nat.cast_sub hk0_le_R]; simp only [δx, x0, a']; ring
    have hNy_real : ((R - l0 : ℕ) : ℝ) = (R : ℝ) + b - d - δy := by
      rw [Nat.cast_sub hl0_le_R]; simp only [δy, y0]; ring
    have hη : δx + δy - (χ : ℝ) ≤ 1 := by
      simp only [χ]
      split_ifs with hdiag
      · push_cast; linarith only [hδx_le1, hδy_le1]
      · push_cast; linarith only [hdiag]
    have h2d : 2 * d = Real.sqrt 2 * (R : ℝ) := by
      have : Real.sqrt 2 * (2 * d) = Real.sqrt 2 * (Real.sqrt 2 * (R : ℝ)) := by
        simp only [d]; field_simp [h2pos.ne']; linarith only [h2sq]
      exact mul_left_cancel₀ h2pos.ne' this
    have hsqrt2_lt : Real.sqrt 2 * (R : ℝ) < ((m : ℝ) + 1) / 2 := by
      have hlt : Real.sqrt 8 * (R : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [sqrt_eight_eq] at hlt
      linarith only [hlt]
    have hstrict : 2 * (R : ℝ) - (m : ℝ) / 2 - 1 < ((corners (R : ℝ) a b).ncard : ℝ) := by
      rw [hNx_real, hNy_real] at hcount'
      exact min_final_ineq hcount' hη ha1 hb0 (by rw [h2d]; exact hsqrt2_lt)
    set c : ℕ := (m + 1) / 2
    have hm_le_2c : (m : ℝ) ≤ 2 * (c : ℝ) := by
      exact_mod_cast (show m ≤ 2 * c by omega)
    have hc_lt_2R : c ≤ 2 * R := by
      have := floor_sqrt_eight_mul_lt_three_mul hR
      omega
    have hsub_cast : ((2 * R - c : ℕ) : ℝ) = 2 * (R : ℝ) - (c : ℝ) := by
      rw [Nat.cast_sub hc_lt_2R]; push_cast; rfl
    have hgt_nat : ((2 * R - c : ℕ) : ℝ) - 1 < ((corners (R : ℝ) a b).ncard : ℝ) := by
      linarith only [hstrict, hm_le_2c, hsub_cast]
    have hlt_nat : 2 * R - c < (corners (R : ℝ) a b).ncard + 1 := by
      exact_mod_cast (by push_cast; linarith only [hgt_nat] :
        ((2 * R - c : ℕ) : ℝ) < (((corners (R : ℝ) a b).ncard + 1 : ℕ) : ℝ))
    omega

/-- `thm:min` (lower bound over all `(a, b) ∈ ℝ²`): `rank_F D_R(0, 1/2) ≤ rank_F D_R(a, b)`. -/
theorem eRank_disk_ge_zero_half (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) (a b : ℝ) :
    (disk F (R : ℝ) 0 (1 / 2)).eRank ≤ (disk F (R : ℝ) a b).eRank := by
  obtain ⟨a', ha', b', hb', heq⟩ := exists_reduced_centre a b
  rw [← heq (R : ℝ) F, eRank_disk_zero_half F hR, eRank_disk, nat_ceil_div_two]
  rcases le_total b' a' with hba | hab
  · exact_mod_cast ncard_corners_ge_zero_half_of_triangle hR hb'.1 hba ha'.2
  · rw [← ncard_corners_swap]
    exact_mod_cast ncard_corners_ge_zero_half_of_triangle hR ha'.1 hab hb'.2

/-- `thm:min`: over every field `F` and integer `R ≥ 1`, the minimum rank over all `(a, b) ∈ ℝ²`
is attained at `(0, 1/2)` and equals `2R - ⌈m/2⌉ = 2R - round(√2 R)`. -/
theorem isLeast_eRank_disk (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) :
    IsLeast (Set.range fun p : ℝ × ℝ => (disk F (R : ℝ) p.1 p.2).eRank)
      ((2 * R - ⌈(⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℝ) / 2⌉₊ : ℕ) : ℕ∞) := by
  refine ⟨⟨(0, 1 / 2), eRank_disk_zero_half F hR⟩, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩
  rw [← eRank_disk_zero_half F hR]
  exact eRank_disk_ge_zero_half F hR a b

theorem isLeast_eRank_disk_round (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) :
    IsLeast (Set.range fun p : ℝ × ℝ => (disk F (R : ℝ) p.1 p.2).eRank)
      ((2 * R - (round (Real.sqrt 2 * (R : ℝ))).toNat : ℕ) : ℕ∞) := by
  rw [round_sqrt_two_mul_eq hR, Int.toNat_natCast, ← nat_ceil_div_two]
  exact isLeast_eRank_disk F hR

end MinRank

end LatticeDisk
