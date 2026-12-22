import LatticeDisk.Claims.MinCells.Count

/-!
# Where the corners sit at a centre of minimum rank

The folded distances to `b` come in pairs, close together when `b` is near `0` (`k - b` and `k + b`)
or near `1/2` (`n + b` and `n + 1 - b`). If `b` is at least as near to `{0, 1/2}` as `a` is, then at
a centre of minimum rank no corner has the lower member of a pair as its second coordinate, with one
exception: the corner `(R - a, k - b)` when `(a, R - b)` lies outside the disk.
-/

namespace LatticeDisk

namespace MinCells

lemma lt_sq_of_le {ρ p q p' q' : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h1 : p ≤ p') (h2 : q ≤ q')
    (h : ρ < p ^ 2 + q ^ 2) : ρ < p' ^ 2 + q' ^ 2 := by nlinarith

lemma add_mem_folded (a : ℝ) (ha : 0 ≤ a) (m : ℕ) : a + m ∈ folded a :=
  ⟨-m, by push_cast; rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m])]; ring⟩

lemma one_sub_add_mem_folded (a : ℝ) (ha : a ≤ 1) (m : ℕ) : 1 - a + m ∈ folded a :=
  ⟨m + 1, by push_cast; rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])]; ring⟩

lemma folded_cases {a x : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) (hx : x ∈ folded a) :
    ∃ m : ℕ, x = a + m ∨ x = 1 - a + m := by
  obtain ⟨i, rfl⟩ := hx
  rcases le_or_gt i 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -m := ⟨i.natAbs, by omega⟩
    refine ⟨m, Or.inl ?_⟩
    push_cast
    rw [abs_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) m])]; ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨(i - 1).natAbs, by omega⟩
    refine ⟨m, Or.inr ?_⟩
    push_cast
    rw [abs_of_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) m])]; ring

namespace Grid

variable {R : ℕ} {a b cx cy : ℝ} (G : Grid R a b cx cy)
include G

/-- `P` lies strictly inside a cell of the sublattice whose far corner directions are out. -/
lemma false_of_cell {x y : ℝ} {m n : ℕ} (hP : (x, y) ∈ quarterDisk (R : ℝ) a b)
    (hx1 : cx + m ≤ x) (hx2 : x ≤ cx + m + 1) (hy1 : cy + n ≤ y) (hy2 : y ≤ cy + n + 1)
    (hr : (R : ℝ) ^ 2 < (cx + m + 1) ^ 2 + y ^ 2) (hu : (R : ℝ) ^ 2 < x ^ 2 + (cy + n + 1) ^ 2)
    (hg : 1 ≤ (x - (cx + m)) + (y - (cy + n))) : False := by
  have hcx := G.cx0
  have hcy := G.cy0
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hin : x ^ 2 + y ^ 2 ≤ (R : ℝ) ^ 2 := hP.2.2
  by_cases h1 : In R cx cy m (n + 1)
  · refine G.false_of_extra hP fun u v huv => ?_
    obtain ⟨-, -, h4⟩ := G.mem_top.1 huv
    rcases le_or_gt u m with hu' | hu'
    · have hv : n + 1 ≤ v := by
        by_contra! hv
        exact h4 (G.down _ _ _ _ hu' (by omega) h1)
      have hv' : (n : ℝ) + 1 ≤ v := by exact_mod_cast hv
      exact lt_sq_of_le (by linarith) (by linarith) (le_max_left _ _)
        (le_trans (by linarith) (le_max_right _ _)) hu
    · have hu'' : (m : ℝ) + 1 ≤ u := by exact_mod_cast hu'
      exact lt_sq_of_le (by linarith) (by linarith) (le_trans (by linarith) (le_max_right _ _))
        (le_max_left _ _) hr
  by_cases h2 : In R cx cy (m + 1) n
  · refine G.false_of_extra hP fun u v huv => ?_
    obtain ⟨-, h3, -⟩ := G.mem_top.1 huv
    rcases le_or_gt v n with hv' | hv'
    · have hu' : m + 1 ≤ u := by
        by_contra! hu'
        exact h3 (G.down _ _ _ _ (by omega) hv' h2)
      have hu'' : (m : ℝ) + 1 ≤ u := by exact_mod_cast hu'
      exact lt_sq_of_le (by linarith) (by linarith) (le_trans (by linarith) (le_max_right _ _))
        (le_max_left _ _) hr
    · have hv'' : (n : ℝ) + 1 ≤ v := by exact_mod_cast hv'
      exact lt_sq_of_le (by linarith) (by linarith) (le_max_left _ _)
        (le_trans (by linarith) (le_max_right _ _)) hu
  have hS := add_le_sqrt_two (R := R) hin
  refine G.false_of_sum_le (m := m) (n := n) (g := 1) ?_ (by linarith) (by linarith [G.sum])
  intro u v huv
  by_contra! hlt
  rcases le_or_gt u m with hu' | hu'
  · obtain ⟨k, rfl⟩ : ∃ k, m = u + k := ⟨m - u, by omega⟩
    have h3 : In R cx cy u (n + 1 + k) := G.down _ _ _ _ le_rfl (by omega) huv
    have h3 : (cx + u) ^ 2 + (cy + ((n + 1 + k : ℕ) : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := h3
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    push_cast at h3 hx1 hx2 hg
    apply h1
    have := conv_real (x := cx + u) (y := cy + (n + 1 + k)) (s := k) (t := x - (cx + u)) hk
      (by linarith) h3 (by nlinarith)
    show (cx + ((u + k : ℕ) : ℝ)) ^ 2 + (cy + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2
    push_cast; linarith
  · obtain ⟨k, l, hk, hkn⟩ : ∃ k l, n = l + k ∧ m + 1 + k ≤ u ∧ l ≤ v := by
      rcases le_total (u - (m + 1)) n with h | h
      · exact ⟨u - (m + 1), n - (u - (m + 1)), by omega, by omega, by omega⟩
      · exact ⟨n, 0, by omega, by omega, by omega⟩
    subst hk
    have h3 : In R cx cy (m + 1 + k) l := G.down _ _ _ _ hkn.1 hkn.2 huv
    have h3 : (cx + ((m + 1 + k : ℕ) : ℝ)) ^ 2 + (cy + l) ^ 2 ≤ (R : ℝ) ^ 2 := h3
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hl : (0 : ℝ) ≤ l := Nat.cast_nonneg _
    push_cast at h3 hy1 hy2 hg
    apply h2
    have := conv_real (ρ := (R : ℝ) ^ 2) (x := cy + l) (y := cx + (m + 1 + k)) (s := k)
      (t := cx + m + 1 + k - x) hk (by linarith) (by linarith) (by nlinarith)
    show (cx + ((m + 1 : ℕ) : ℝ)) ^ 2 + (cy + ((l + k : ℕ) : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2
    push_cast; linarith

/-- `P` lies on a row of the sublattice, strictly between two columns, and the next height `y'` is
out at `P` but in at the column before it. -/
lemma false_of_row_step {x y' : ℝ} {m n : ℕ} (hP : (x, cy + n) ∈ quarterDisk (R : ℝ) a b)
    (hy' : y' ∈ folded b) (hx1 : cx + m ≤ x) (h1 : cy + n ≤ y') (h2 : y' ≤ cy + n + 1)
    (hr : (R : ℝ) ^ 2 < (cx + m + 1) ^ 2 + (cy + n) ^ 2) (hu : (R : ℝ) ^ 2 < x ^ 2 + y' ^ 2)
    (hin : (cx + m) ^ 2 + y' ^ 2 ≤ (R : ℝ) ^ 2) : False := by
  have hcx := G.cx0
  have hcy := G.cy0
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hr' : ∀ u : ℕ, m + 1 ≤ u → ∀ X Y : ℝ, cy + n ≤ Y → (R : ℝ) ^ 2 < (max X (cx + u)) ^ 2 + Y ^ 2 := by
    intro u hu' X Y hY
    have hu'' : (m : ℝ) + 1 ≤ u := by exact_mod_cast hu'
    exact lt_sq_of_le (by linarith) (by linarith) (le_trans (by linarith) (le_max_right _ _)) hY hr
  by_cases h3 : In R cx cy m (n + 1)
  · refine G.false_of_extra hP fun u v huv => ?_
    obtain ⟨-, -, h4⟩ := G.mem_top.1 huv
    rcases le_or_gt u m with hu' | hu'
    · have hv : n + 1 ≤ v := by
        by_contra! hv
        exact h4 (G.down _ _ _ _ hu' (by omega) h3)
      have hv' : (n : ℝ) + 1 ≤ v := by exact_mod_cast hv
      exact lt_sq_of_le (by linarith) (by linarith) (le_max_left _ _)
        (le_trans (by linarith) (le_max_right _ _)) hu
    · exact hr' u hu' _ _ (le_max_left _ _)
  · have hmn : In R cx cy m n := by
      show (cx + m) ^ 2 + (cy + n) ^ 2 ≤ (R : ℝ) ^ 2
      nlinarith
    have h3' : (R : ℝ) ^ 2 < (cx + m) ^ 2 + (cy + n + 1) ^ 2 := by
      have : ¬ (cx + m) ^ 2 + (cy + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := h3
      push_cast at this
      linarith
    have hq₀ : (m, n) ∈ G.top := by
      refine G.mem_top.2 ⟨hmn, fun h => ?_, h3⟩
      have : (cx + ((m + 1 : ℕ) : ℝ)) ^ 2 + (cy + n) ^ 2 ≤ (R : ℝ) ^ 2 := h
      push_cast at this
      linarith
    refine G.false_of_replace hq₀ hP (Q := (cx + m, y')) ⟨G.hx m, hy', hin⟩ ?_ ?_
    · exact lt_sq_of_le (by linarith) (by linarith) (le_max_left _ _) (le_max_right _ _) hu
    · intro u v huv hne
      obtain ⟨-, h4, h5⟩ := G.mem_top.1 huv
      rcases le_or_gt u m with hu' | hu'
      · have hv : n + 1 ≤ v := by
          by_contra! hv
          rcases hu'.eq_or_lt with rfl | hu'
          · rcases (Nat.lt_succ_iff.1 hv).eq_or_lt with rfl | hv
            · exact hne rfl
            · exact h5 (G.down _ _ _ _ le_rfl hv hmn)
          · exact h4 (G.down _ _ _ _ hu' (by omega) hmn)
        have hv' : (n : ℝ) + 1 ≤ v := by exact_mod_cast hv
        constructor
        · exact lt_sq_of_le (by linarith) (by linarith) (le_max_left _ _)
            (le_trans (by linarith) (le_max_right _ _)) hu
        · exact lt_sq_of_le (by linarith) (by linarith) (le_max_left _ _)
            (le_trans (by linarith) (le_max_right _ _)) h3'
      · exact ⟨hr' u hu' _ _ (le_max_left _ _), hr' u hu' _ _ (h1.trans (le_max_left _ _))⟩

/-- `(cx + m, cy + n)` has neither neighbour in the disk and lies near the diagonal, so it has the
largest coordinate sum. -/
lemma false_of_near_diagonal {m n : ℕ} {g : ℝ}
    (hu : (R : ℝ) ^ 2 < (cx + m) ^ 2 + (cy + n + 1) ^ 2)
    (hr : (R : ℝ) ^ 2 < (cx + m + 1) ^ 2 + (cy + n) ^ 2)
    (hl1 : cx + m - 2 ≤ cy + n) (hl2 : cy + n ≤ cx + m + 2)
    (hS : (cx + m) + (cy + n) ≤ Real.sqrt 2 * R - g) (hg : 3 / 2 ≤ g + cx + cy) : False := by
  have hcx := G.cx0
  have hcy := G.cy0
  have h1 : ¬ In R cx cy m (n + 1) := fun h => by
    have : (cx + m) ^ 2 + (cy + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := h
    push_cast at this; linarith
  have h2 : ¬ In R cx cy (m + 1) n := fun h => by
    have : (cx + ((m + 1 : ℕ) : ℝ)) ^ 2 + (cy + n) ^ 2 ≤ (R : ℝ) ^ 2 := h
    push_cast at this; linarith
  refine G.false_of_sum_le ?_ hS hg
  intro u v huv
  by_contra! hlt
  rcases le_or_gt u m with hu' | hu'
  · obtain ⟨k, rfl⟩ : ∃ k, m = u + k := ⟨m - u, by omega⟩
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h1 (G.down _ _ _ _ le_rfl (by omega) huv)
    have h3 : In R cx cy u (n + 1 + k) := G.down _ _ _ _ le_rfl (by omega) huv
    have h3 : (cx + u) ^ 2 + (cy + ((n + 1 + k : ℕ) : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2 := h3
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h3 hl1 hl2
    apply h1
    have := conv_real (x := cx + u) (y := cy + (n + 1 + k)) (s := k)
      (t := cy + (n + 1 + k) - (cx + u)) (by linarith) (by linarith) h3 (by linarith)
    show (cx + ((u + k : ℕ) : ℝ)) ^ 2 + (cy + ((n + 1 : ℕ) : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2
    push_cast; linarith
  · obtain ⟨k, l, hk, hkn⟩ : ∃ k l, n = l + k ∧ m + 1 + k ≤ u ∧ l ≤ v := by
      rcases le_total (u - (m + 1)) n with h | h
      · exact ⟨u - (m + 1), n - (u - (m + 1)), by omega, by omega, by omega⟩
      · exact ⟨n, 0, by omega, by omega, by omega⟩
    subst hk
    have h3 : In R cx cy (m + 1 + k) l := G.down _ _ _ _ hkn.1 hkn.2 huv
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · exact h2 h3
    have h3 : (cx + ((m + 1 + k : ℕ) : ℝ)) ^ 2 + (cy + l) ^ 2 ≤ (R : ℝ) ^ 2 := h3
    have hk : (1 : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h3 hl1 hl2
    apply h2
    have := conv_real (ρ := (R : ℝ) ^ 2) (x := cy + l) (y := cx + (m + 1 + k)) (s := k)
      (t := cx + (m + 1 + k) - (cy + l)) (by linarith) (by linarith) (by linarith) (by linarith)
    show (cx + ((m + 1 : ℕ) : ℝ)) ^ 2 + (cy + ((l + k : ℕ) : ℝ)) ^ 2 ≤ (R : ℝ) ^ 2
    push_cast; linarith

/-- `P` lies on a row, between two columns, and near enough to the diagonal in case the next height
is out at the column before it. -/
lemma false_of_row {x y' g : ℝ} {m n : ℕ} (hP : (x, cy + n) ∈ quarterDisk (R : ℝ) a b)
    (hy' : y' ∈ folded b) (hx1 : cx + m ≤ x) (h1 : cy + n ≤ y') (h2 : y' ≤ cy + n + 1)
    (hr : (R : ℝ) ^ 2 < (cx + m + 1) ^ 2 + (cy + n) ^ 2) (hu : (R : ℝ) ^ 2 < x ^ 2 + y' ^ 2)
    (hS : (cx + m) + (cy + n) ≤ Real.sqrt 2 * R - g) (hg : 3 / 2 ≤ g + cx + cy)
    (hl : (R : ℝ) ^ 2 < (cx + m) ^ 2 + y' ^ 2 → cx + m - 2 ≤ cy + n ∧ cy + n ≤ cx + m + 2) :
    False := by
  rcases le_or_gt ((cx + m) ^ 2 + y' ^ 2) ((R : ℝ) ^ 2) with h | h
  · exact G.false_of_row_step hP hy' hx1 h1 h2 hr hu h
  · have hcx := G.cx0
    have hcy := G.cy0
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    exact G.false_of_near_diagonal
      (lt_sq_of_le (by linarith) (by linarith) le_rfl h2 h) hr (hl h).1 (hl h).2 hS hg

end Grid

/-- A centre in `(0, 1/2)²` of small rank. -/
structure Small (R : ℕ) (a b : ℝ) : Prop where
  hR : 1 ≤ R
  a0 : 0 < a
  a1 : a < 1 / 2
  b0 : 0 < b
  b1 : b < 1 / 2
  hmin : ((corners (R : ℝ) a b).ncard : ℝ) < 2 * R - Real.sqrt 2 * R + 1 / 2

lemma swap_mem_quarterDisk {ρ a b x y : ℝ} (h : (x, y) ∈ quarterDisk ρ a b) :
    (y, x) ∈ quarterDisk ρ b a := ⟨h.2.1, h.1, by have := h.2.2; simp only at this ⊢; linarith⟩

lemma corner_out_right {ρ a b x y x' : ℝ} (h : (x, y) ∈ corners ρ a b) (hx' : x' ∈ folded a)
    (hlt : x < x') : ρ ^ 2 < x' ^ 2 + y ^ 2 := by
  by_contra! hle
  have := h.eq_of_le (show (x', y) ∈ quarterDisk ρ a b from ⟨hx', h.prop.2.1, hle⟩)
    ⟨hlt.le, le_rfl⟩
  exact hlt.ne (congrArg Prod.fst this)

lemma corner_out_up {ρ a b x y y' : ℝ} (h : (x, y) ∈ corners ρ a b) (hy' : y' ∈ folded b)
    (hlt : y < y') : ρ ^ 2 < x ^ 2 + y' ^ 2 := by
  by_contra! hle
  have := h.eq_of_le (show (x, y') ∈ quarterDisk ρ a b from ⟨h.prop.1, hy', hle⟩)
    ⟨le_rfl, hlt.le⟩
  exact hlt.ne (congrArg Prod.snd this)

namespace Small

variable {R : ℕ} {a b : ℝ} (S : Small R a b)
include S

lemma grid {cx cy : ℝ} (hx : cx = a ∨ cx = 1 - a) (hy : cy = b ∨ cy = 1 - b)
    (hsum : 1 / 2 ≤ cx + cy) (topx : (cx + (R - 1)) ^ 2 + cy ^ 2 ≤ (R : ℝ) ^ 2)
    (topy : cx ^ 2 + (cy + (R - 1)) ^ 2 ≤ (R : ℝ) ^ 2) : Grid R a b cx cy where
  hR := S.hR
  cx0 := by have := S.a0; have := S.a1; rcases hx with rfl | rfl <;> linarith
  cy0 := by have := S.b0; have := S.b1; rcases hy with rfl | rfl <;> linarith
  hx := fun m => by
    rcases hx with rfl | rfl
    · exact add_mem_folded _ S.a0.le m
    · exact one_sub_add_mem_folded _ (by linarith [S.a1]) m
  hy := fun n => by
    rcases hy with rfl | rfl
    · exact add_mem_folded _ S.b0.le n
    · exact one_sub_add_mem_folded _ (by linarith [S.b1]) n
  sum := hsum
  topx := topx
  topy := topy
  hmin := S.hmin

set_option maxHeartbeats 1000000 in
/-- Near `b = 1/2` no corner has the lower height `b + n` of a pair. -/
theorem no_low_corner_half (h1 : 1 / 4 ≤ b) (h2 : 1 / 2 ≤ a + b) (h3 : a ≤ b) {x : ℝ} {n : ℕ}
    (hc : (x, b + n) ∈ corners (R : ℝ) a b) : False := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast S.hR
  have ha0 := S.a0
  have ha1 := S.a1
  have hb0 := S.b0
  have hb1 := S.b1
  have hP := hc.prop
  have hin : x ^ 2 + (b + n) ^ 2 ≤ (R : ℝ) ^ 2 := hP.2.2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hx0 := folded_nonneg hP.1
  have hup : (R : ℝ) ^ 2 < x ^ 2 + (1 - b + n) ^ 2 :=
    corner_out_up hc (one_sub_add_mem_folded b (by linarith) n) (by linarith)
  have hS := Grid.add_le_sqrt_two (R := R) hin
  -- the grid that is always available
  have G' : Grid R a b a (1 - b) := by
    have e1 : (1 - b) * (1 - b) ≤ (1 - a) * (2 * R - 1 + a) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have e2 : a * a ≤ b * (2 * R - b) := mul_le_mul h3 (by linarith) ha0.le hb0.le
    exact S.grid (Or.inl rfl) (Or.inr rfl) (by linarith) (by linarith) (by linarith)
  obtain ⟨m, rfl | rfl⟩ := folded_cases ha0.le (by linarith) hP.1
  · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hright : (R : ℝ) ^ 2 < (1 - a + m) ^ 2 + (b + n) ^ 2 :=
      corner_out_right hc (one_sub_add_mem_folded a (by linarith) m) (by linarith)
    rcases le_or_gt ((R - a) ^ 2 + (1 - b) ^ 2) ((R : ℝ) ^ 2) with htop | htop
    · have G : Grid R a b (1 - a) (1 - b) := by
        refine S.grid (Or.inr rfl) (Or.inr rfl) (by linarith) (by linarith) ?_
        rcases S.hR.eq_or_lt with hR1 | hR2
        · have : (R : ℝ) = 1 := by rw [← hR1]; norm_num
          rw [this] at htop ⊢
          linarith
        · have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR2
          have e1 : (1 - a) * (1 - a) ≤ (1 / 2 + b) * (1 / 2 + b) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
          have e2 : 0 ≤ (b - 1 / 4) * (1 / 2 - b) := mul_nonneg (by linarith) (by linarith)
          have e3 : b * (4 - b) ≤ b * (2 * R - b) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
          linarith
      rcases m with _ | m
      · refine G.false_of_extra hP fun u v _ => ?_
        have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
        push_cast at hright
        exact lt_sq_of_le (by linarith) (by linarith) (le_trans (by linarith) (le_max_right _ _))
          (le_max_left _ _) hright
      · push_cast at hP hright hup hin hS
        rcases n with _ | n
        · refine G.false_of_extra (P := (a + (m + 1), b + (0 : ℕ))) (by simpa using hP) fun u v _ => ?_
          have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
          have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
          push_cast at hright hup
          rcases le_or_gt u m with hu | hu
          · exact lt_sq_of_le (by linarith) (by linarith) (le_max_left _ _)
              (le_trans (by linarith) (le_max_right _ _)) hup
          · have hu' : (m : ℝ) + 1 ≤ u := by exact_mod_cast hu
            exact lt_sq_of_le (by linarith) (by linarith)
              (le_trans (by linarith) (le_max_right _ _)) (le_trans (by push_cast; linarith) (le_max_left _ _)) hright
        · push_cast at hP hright hup
          exact G.false_of_cell (m := m) (n := n) hP (by linarith) (by linarith) (by linarith)
            (by linarith) (by linarith) (by linarith) (by linarith)
    · rcases n with _ | n
      · -- `(a + m, 1 - b)` is in the disk
        have hmR : (m : ℝ) ≤ R - 1 := by
          have h4 : a + m ≤ R := abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
          have h5 : (m : ℝ) < R := by linarith
          have h6 : m + 1 ≤ R := by exact_mod_cast h5
          have h7 : (m : ℝ) + 1 ≤ R := by exact_mod_cast h6
          linarith
        have e1 := G'.topx
        push_cast at hup
        have e2 : (a + m) ^ 2 ≤ (a + (R - 1)) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
        have e3 : (1 - b + 0) ^ 2 = (1 - b) ^ 2 := by ring
        linarith
      push_cast at hP hright hup hin hS hn0
      have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      rcases le_or_gt (a + m) (b + (n + 1)) with hxy | hxy
      · refine G'.swap.false_of_row (x := b + (n + 1)) (y' := 1 - a + m) (g := 2 * b) (m := n)
          (n := m) (swap_mem_quarterDisk hP) (one_sub_add_mem_folded a (by linarith) m)
          (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
          (by linarith) fun hout => ⟨?_, by linarith⟩
        by_contra! hlt
        have e1 : (1 - 2 * a) * (2 * m + 1) ≤ 2 * b * (2 * n) :=
          mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
        linarith
      · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
          refine ⟨m - 1, ?_⟩
          have : (0 : ℝ) < m := by linarith
          have : 0 < m := by exact_mod_cast this
          omega
        push_cast at hP hright hup hin hS hm0 hxy
        have hmn : (n : ℝ) + 1 ≤ m := by
          have h4 : (n : ℝ) + 1 < m + 1 := by linarith
          have h5 : n + 1 < m + 1 := by exact_mod_cast h4
          exact_mod_cast (by omega : n + 1 ≤ m)
        have hxR : a + (m + 1) ≤ R := abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
        have hax : 4 * a * (a + (m + 1)) ≤ 9 / 8 + 2 * a ^ 2 := by
          have e1 : a * (a + (m + 1)) ≤ a * R := mul_le_mul_of_nonneg_left hxR ha0.le
          have e2 : (1 - b) ^ 2 ≤ (3 / 4) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
          linarith
        have hP1 : (1 - a + m, 1 - b + ((n + 1 : ℕ) : ℝ)) ∈ quarterDisk (R : ℝ) a b := by
          refine ⟨one_sub_add_mem_folded a (by linarith) m, one_sub_add_mem_folded b (by linarith) _, ?_⟩
          push_cast
          have h4 : (1 - 2 * b) * (2 * (n + 1) + 1) ≤ 2 * a * (2 * (m + 1)) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
          linarith
        refine G'.false_of_row (x := 1 - a + m) (y' := b + ((n + 2 : ℕ) : ℝ)) (g := 2 * b) (m := m)
          (n := n + 1) hP1 (add_mem_folded b hb0.le _) (by linarith) (by push_cast; linarith)
          (by push_cast; linarith) (by push_cast; linarith) ?_ (by push_cast; linarith)
          (by linarith) fun hout => ?_
        · push_cast
          have e1 : 1 / 4 * 2 ≤ b * (n + 2) :=
            mul_le_mul h1 (by linarith) (by norm_num) hb0.le
          have e2 : 0 ≤ a ^ 2 := sq_nonneg a
          linarith
        · push_cast at hout ⊢
          constructor <;> linarith
  · have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have hright : (R : ℝ) ^ 2 < (a + (m + 1)) ^ 2 + (b + n) ^ 2 := by
      have := corner_out_right hc (add_mem_folded a ha0.le (m + 1)) (by push_cast; linarith)
      push_cast at this
      exact this
    rcases n with _ | n
    · refine G'.false_of_extra hP fun u v _ => ?_
      have hv0 : (0 : ℝ) ≤ v := Nat.cast_nonneg _
      push_cast at hright hup
      rcases le_or_gt u m with hu | hu
      · exact lt_sq_of_le (by linarith) (by linarith) (le_max_left _ _)
          (le_trans (by linarith) (le_max_right _ _)) hup
      · have hu' : (m : ℝ) + 1 ≤ u := by exact_mod_cast hu
        exact lt_sq_of_le (by linarith) (by linarith)
          (le_trans (by linarith) (le_max_right _ _)) (le_trans (by push_cast; linarith) (le_max_left _ _)) hright
    · push_cast at hP hright hup
      exact G'.false_of_cell (m := m) (n := n) hP (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 1000000 in
/-- Near `b = 0` the only corner with a lower height `n + 1 - b` is in the column `R - a`, and it
needs `(a, R - b)` to be outside the disk. -/
theorem low_corner_zero (h1 : b ≤ a) (h2 : a + b ≤ 1 / 2) {x : ℝ} {n : ℕ}
    (hc : (x, 1 - b + n) ∈ corners (R : ℝ) a b) :
    x = R - a ∧ (R : ℝ) ^ 2 < a ^ 2 + (R - b) ^ 2 := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast S.hR
  have ha0 := S.a0
  have ha1 := S.a1
  have hb0 := S.b0
  have hb1 := S.b1
  have hP := hc.prop
  have hin : x ^ 2 + (1 - b + n) ^ 2 ≤ (R : ℝ) ^ 2 := hP.2.2
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hx0 := folded_nonneg hP.1
  have hup : (R : ℝ) ^ 2 < x ^ 2 + (b + (n + 1)) ^ 2 := by
    have := corner_out_up hc (add_mem_folded b hb0.le (n + 1)) (by push_cast; linarith)
    push_cast at this
    exact this
  have hS := Grid.add_le_sqrt_two (R := R) hin
  have G : Grid R a b (1 - a) b := by
    have e1 : b * b ≤ a * (2 * R - a) := mul_le_mul h1 (by linarith) hb0.le ha0.le
    have e2 : (1 - a) * (1 - a) ≤ (1 - b) * (2 * R - 1 + b) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    exact S.grid (Or.inr rfl) (Or.inl rfl) (by linarith) (by linarith) (by linarith)
  obtain ⟨m, rfl | rfl⟩ := folded_cases ha0.le (by linarith) hP.1
  · exfalso
    have hright : (R : ℝ) ^ 2 < (1 - a + m) ^ 2 + (1 - b + n) ^ 2 :=
      corner_out_right hc (one_sub_add_mem_folded a (by linarith) m) (by linarith)
    rcases m with _ | m
    · refine G.false_of_extra hP fun u v _ => ?_
      have hu0 : (0 : ℝ) ≤ u := Nat.cast_nonneg _
      push_cast at hright
      exact lt_sq_of_le (by linarith) (by linarith) (le_trans (by linarith) (le_max_right _ _))
        (le_max_left _ _) hright
    · push_cast at hP hright hup
      exact G.false_of_cell (m := m) (n := n) hP (by linarith) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith) (by linarith)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hright : (R : ℝ) ^ 2 < (a + (m + 1)) ^ 2 + (1 - b + n) ^ 2 := by
    have := corner_out_right hc (add_mem_folded a ha0.le (m + 1)) (by push_cast; linarith)
    push_cast at this
    exact this
  have hright' : (R : ℝ) ^ 2 < (1 - a + (m + 1)) ^ 2 + (1 - b + n) ^ 2 :=
    lt_sq_of_le (by linarith) (by linarith) (by linarith) le_rfl hright
  rcases le_or_gt (1 - a + m) (1 - b + n) with hxy | hxy
  · exfalso
    refine G.swap.false_of_row (x := 1 - b + n) (y' := a + ((m + 1 : ℕ) : ℝ)) (g := 1 - 2 * b)
      (m := n) (n := m) (swap_mem_quarterDisk hP) (add_mem_folded a ha0.le _)
      (by linarith) (by push_cast; linarith) (by push_cast; linarith) (by linarith)
      (by push_cast; linarith) (by linarith) (by linarith) fun hout => ⟨?_, by linarith⟩
    push_cast at hout
    by_contra! hlt
    have e1 : 2 * a * (2 * m + 2) ≤ (1 - 2 * b) * (2 * n + 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  rcases le_or_gt (a ^ 2 + (R - b) ^ 2) ((R : ℝ) ^ 2) with htop | htop
  · exfalso
    have G1 : Grid R a b a (1 - b) := by
      refine S.grid (Or.inl rfl) (Or.inr rfl) (by linarith) ?_ (by linarith)
      rcases S.hR.eq_or_lt with hR1 | hR2
      · have : (R : ℝ) = 1 := by rw [← hR1]; norm_num
        rw [this] at htop ⊢
        linarith
      · have hR2 : (2 : ℝ) ≤ R := by exact_mod_cast hR2
        have e1 : 1 / 2 * 3 ≤ (1 - a) * (2 * R - 1 + a) :=
          mul_le_mul (by linarith) (by linarith) (by norm_num) (by linarith)
        have e2 : (1 - b) ^ 2 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
        linarith
    refine G1.false_of_row (x := 1 - a + m) (y' := b + ((n + 1 : ℕ) : ℝ)) (g := 1 - 2 * a)
      (m := m) (n := n) hP (add_mem_folded b hb0.le _) (by linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by linarith) (by push_cast; linarith) (by linarith) (by linarith)
      fun hout => ⟨?_, by linarith⟩
    push_cast at hout
    by_contra! hlt
    have e1 : 2 * b * (2 * n + 2) ≤ (1 - 2 * a) * (2 * m + 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  refine ⟨?_, htop⟩
  have hmR : m + 1 ≤ R := by
    have h4 : 1 - a + m ≤ R := abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
    have h5 : (m : ℝ) < R := by linarith
    exact_mod_cast h5
  rcases hmR.eq_or_lt with h4 | h4
  · have : (R : ℝ) = m + 1 := by rw [← h4]; push_cast; ring
    rw [this]; ring
  exfalso
  have hmR' : (m : ℝ) + 2 ≤ R := by exact_mod_cast h4
  -- the corner is well to the right of the diagonal
  have hnm : (n : ℝ) + 1 ≤ m := by
    have h5 : (n : ℝ) < m := by linarith
    exact_mod_cast h5
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := by
    refine ⟨m - 1, ?_⟩
    have : (0 : ℝ) < m := by linarith
    have : 0 < m := by exact_mod_cast this
    omega
  push_cast at hP hin hright hright' hup hxy hS hnm hmR' hm0
  -- the column before it reaches one step further up
  have hQ1 : (a + (m + 1)) ^ 2 + (1 - b + (n + 1)) ^ 2 ≤ (R : ℝ) ^ 2 := by
    by_contra! hout1
    have h5 : 2 * b * (2 * (n + 1)) ≤ (1 - 2 * a) * (2 * m + 3) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have hP1 : (a + ((m + 1 : ℕ) : ℝ), b + ((n + 1 : ℕ) : ℝ)) ∈ quarterDisk (R : ℝ) a b := by
      refine ⟨add_mem_folded a ha0.le _, add_mem_folded b hb0.le _, ?_⟩
      push_cast
      linarith
    refine G.false_of_row (x := a + ((m + 1 : ℕ) : ℝ)) (y' := 1 - b + ((n + 1 : ℕ) : ℝ))
      (g := 1 - 2 * b) (m := m) (n := n + 1) hP1 (one_sub_add_mem_folded b (by linarith) _)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith) (by push_cast; linarith) (by push_cast; linarith) (by linarith)
      fun hout => ?_
    push_cast at hout ⊢
    constructor <;> linarith
  have hn00 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hm00 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  -- the highest point of the next column of the other kind
  have hx2 : a + ((m + 2 : ℕ) : ℝ) ∈ folded a := add_mem_folded a ha0.le _
  obtain ⟨y2, ⟨hy2, hin2⟩, hmax2⟩ :=
    Set.Finite.exists_maximalFor id {y | y ∈ folded b ∧ (a + ((m + 2 : ℕ) : ℝ)) ^ 2 + y ^ 2 ≤ (R : ℝ) ^ 2}
      ((finite_folded_sq_le b ((R : ℝ) ^ 2)).subset fun y hy =>
        ⟨hy.1, by nlinarith [hy.2, sq_nonneg (a + ((m + 2 : ℕ) : ℝ))]⟩)
      ⟨b, by simpa using add_mem_folded b hb0.le 0, by
        push_cast
        have e1 : (a + (m + 2)) ^ 2 ≤ (R - 1 + a) ^ 2 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 2
        have e2 : 0 ≤ (1 - a) * (R - 1) := mul_nonneg (by linarith) (by linarith)
        have e3 : a ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ ha0.le ha1.le 2
        have e4 : b ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ hb0.le hb1.le 2
        linarith⟩
  have hmax2 : ∀ y ∈ folded b, y2 < y → (R : ℝ) ^ 2 < (a + (m + 2)) ^ 2 + y ^ 2 := by
    intro y hy hlt
    by_contra! hle
    exact absurd (hmax2 (show y ∈ {y | y ∈ folded b ∧
      (a + ((m + 2 : ℕ) : ℝ)) ^ 2 + y ^ 2 ≤ (R : ℝ) ^ 2} from ⟨hy, by push_cast; exact hle⟩) hlt.le)
      (not_le.2 hlt)
  have hP2 : (a + ((m + 2 : ℕ) : ℝ), y2) ∈ quarterDisk (R : ℝ) a b := ⟨hx2, hy2, hin2⟩
  push_cast at hin2
  have hy20 := folded_nonneg hy2
  have hlt2 : y2 < 1 - b + n := by
    by_contra! hge
    have e1 : (1 - b + n) ^ 2 ≤ y2 ^ 2 := pow_le_pow_left₀ (by linarith) hge 2
    linarith
  have hkey : (1 - 2 * b) * (2 * n + 3) < (1 - 2 * a) * (2 * m + 3) := by linarith
  obtain ⟨j, hj⟩ := folded_cases hb0.le (by linarith) hy2
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  -- it is not matched by the column after it
  have hout2 : (R : ℝ) ^ 2 < (1 - a + (m + 2)) ^ 2 + y2 ^ 2 := by
    by_contra! hle
    have h6 : y2 < b + n := by
      by_contra! hge
      have e1 : (b + n) ^ 2 ≤ y2 ^ 2 := pow_le_pow_left₀ (by linarith) hge 2
      linarith
    rcases hj with rfl | rfl
    · have h7 : (j : ℝ) + 1 ≤ n := by
        have : (j : ℝ) < n := by linarith
        exact_mod_cast this
      have h8 := hmax2 _ (one_sub_add_mem_folded b (by linarith) j) (by linarith)
      have h9 : (1 - 2 * b) * (2 * j + 1) ≤ (1 - 2 * b) * (2 * n + 3) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    · have h7 : (j : ℝ) + 1 ≤ n := by
        have : (j : ℝ) < n := by linarith
        exact_mod_cast this
      have h8 := hmax2 _ (add_mem_folded b hb0.le (j + 1)) (by push_cast; linarith)
      push_cast at h8
      have h9 : 2 * b * (2 * (j + 1)) ≤ (1 - 2 * a) * (2 * m + 5) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
      linarith
  rcases hj with rfl | rfl
  · have h7 : (j : ℝ) ≤ n := by
      have : (j : ℝ) < n + 1 := by linarith
      have : j < n + 1 := by exact_mod_cast this
      exact_mod_cast (by omega : j ≤ n)
    refine G.false_of_row_step (y' := 1 - b + j) (m := m + 1) (n := j) hP2
      (one_sub_add_mem_folded b (by linarith) j) (by push_cast; linarith) (by linarith)
      (by linarith) (by push_cast; linarith) ?_ ?_
    · have := hmax2 _ (one_sub_add_mem_folded b (by linarith) j) (by linarith)
      push_cast; linarith
    · push_cast
      have e1 : (1 - b + j) ^ 2 ≤ (1 - b + n) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
      linarith
  · have h8 := hmax2 _ (add_mem_folded b hb0.le (j + 1)) (by push_cast; linarith)
    push_cast at h8
    exact G.false_of_cell (m := m + 1) (n := j) hP2 (by push_cast; linarith) (by push_cast; linarith)
      (by linarith) (by linarith) (by push_cast; linarith) (by push_cast; linarith)
      (by push_cast; linarith)

end Small

end MinCells

end LatticeDisk
