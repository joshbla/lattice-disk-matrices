import LatticeDisk.Claims.MinCells.LowCorner
import LatticeDisk.Extremes.Faces

/-!
# Every minimising cell touches the boundary of the fundamental square

`minimising_cell_touches_boundary`: for every integer `R ≥ 1`, the closure of an open cell of the
arrangement in `Ω = [0, 1/2]²` on which the rank is the global minimum `2R - round(√2 R)` meets
`∂Ω` (`thm:min-cells`). The written proof in the paper is shorter in several places.

From a point of such a cell there is an explicit path to `∂Ω` that crosses no circle. If no corner
sits at the lower height of a pair (`LowCorner.lean`), the path is the shortest segment to `∂Ω` in
the direction of the nearer edge. In the one exceptional case, the path runs between the circles
about `(R, k)` and `(R, -k)` to the point where they meet on `∂Ω`.
-/

namespace LatticeDisk

namespace MinCells

/-- A path-like set joins `z` to `∂Ω` without meeting a circle. -/
def Reaches (R : ℕ) (z : ℝ × ℝ) : Prop :=
  ∃ S : Set (ℝ × ℝ), IsPreconnected S ∧ z ∈ S ∧ S ⊆ omegaInt \ circleUnion R ∧
    ∃ w ∈ omegaBoundary, w ∈ closure S

lemma Reaches.swap {R : ℕ} {z : ℝ × ℝ} (h : Reaches R z) : Reaches R z.swap := by
  obtain ⟨S, h1, h2, h3, w, h4, h5⟩ := h
  refine ⟨Prod.swap '' S, h1.image _ continuous_swap.continuousOn, ⟨z, h2, rfl⟩, ?_, w.swap, ?_, ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨h6, h7⟩ := h3 hx
    refine ⟨⟨h6.2, h6.1⟩, fun h8 => h7 ?_⟩
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 h8
    refine Set.mem_iUnion.2 ⟨p.swap, ?_⟩
    have hp : ((p.1 : ℝ) - x.2) ^ 2 + ((p.2 : ℝ) - x.1) ^ 2 = (R : ℝ) ^ 2 := hp
    show ((p.2 : ℝ) - x.1) ^ 2 + ((p.1 : ℝ) - x.2) ^ 2 = (R : ℝ) ^ 2
    linarith
  · exact ⟨⟨h4.1.2, h4.1.1⟩, fun h6 => h4.2 ⟨h6.2, h6.1⟩⟩
  · exact image_closure_subset_closure_image continuous_swap ⟨w, h5, rfl⟩

lemma reaches_of_curve {R : ℕ} {z : ℝ × ℝ} (γ : ℝ → ℝ × ℝ) (hγ : ContinuousOn γ (Set.Icc 0 1))
    (h1 : γ 1 = z) (h0 : γ 0 ∈ omegaBoundary)
    (hin : ∀ t, 0 < t → t ≤ 1 → γ t ∈ omegaInt \ circleUnion R) : Reaches R z := by
  have hcl : closure (Set.Ioc (0 : ℝ) 1) = Set.Icc 0 1 := closure_Ioc (by norm_num)
  refine ⟨γ '' Set.Ioc 0 1, isPreconnected_Ioc.image γ (hγ.mono Set.Ioc_subset_Icc_self),
    ⟨1, by simp, h1⟩, ?_, γ 0, h0, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    exact hin t ht.1 ht.2
  · exact (hcl.symm ▸ hγ : ContinuousOn γ (closure (Set.Ioc 0 1))).image_closure
      ⟨0, by rw [hcl]; simp, rfl⟩

/-- A centre is off all circles when no pair of folded distances is at distance `R`. -/
lemma notMem_circleUnion {R : ℕ} {a b : ℝ}
    (h : ∀ x ∈ folded a, ∀ y ∈ folded b, x ^ 2 + y ^ 2 ≠ (R : ℝ) ^ 2) : (a, b) ∉ circleUnion R := by
  intro hm
  obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hm
  have hp : ((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2 = (R : ℝ) ^ 2 := hp
  exact h _ ⟨p.1, rfl⟩ _ ⟨p.2, rfl⟩ (by rw [sq_abs, sq_abs]; exact hp)

lemma ne_of_notMem_circleUnion {R : ℕ} {a b : ℝ} (h : (a, b) ∉ circleUnion R) :
    ∀ x ∈ folded a, ∀ y ∈ folded b, x ^ 2 + y ^ 2 ≠ (R : ℝ) ^ 2 := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ he
  rw [sq_abs, sq_abs] at he
  exact h (Set.mem_iUnion.2 ⟨(i, j), he⟩)

/-- Above every point of the disk there is a corner at least as far right and at least as high. -/
lemma exists_corner_ge {ρ a b x y : ℝ} (hx : x ∈ folded a) (hy : y ∈ folded b)
    (h : x ^ 2 + y ^ 2 ≤ ρ ^ 2) : ∃ x' y', (x', y') ∈ corners ρ a b ∧ x ≤ x' ∧ y ≤ y' := by
  obtain ⟨c, h1, h2⟩ := (finite_quarterDisk ρ a b).exists_le_maximal
    (show (x, y) ∈ quarterDisk ρ a b from ⟨hx, hy, h⟩)
  exact ⟨c.1, c.2, h2, h1.1, h1.2⟩

/-- If exactly one member of a pair `y < y'` of consecutive heights is in the disk in column `x`,
there is a corner at height `y`. -/
lemma exists_corner_at {ρ a b x y y' : ℝ} (hx : x ∈ folded a) (hy : y ∈ folded b)
    (hyy' : y ≤ y') (hnext : ∀ v ∈ folded b, y ≤ v → v < y' → v = y)
    (h : x ^ 2 + y ^ 2 ≤ ρ ^ 2) (h' : ρ ^ 2 < x ^ 2 + y' ^ 2) :
    ∃ x', (x', y) ∈ corners ρ a b ∧ x ≤ x' := by
  obtain ⟨x', v, hc, h1, h2⟩ := exists_corner_ge hx hy h
  have h3 : v < y' := by
    by_contra! hle
    have h4 := hc.prop.2.2
    have h5 := folded_nonneg hx
    have h6 := folded_nonneg hy
    simp only at h4
    have h7 := mul_le_mul hle hle (h6.trans hyy') (h6.trans h2)
    have h8 := mul_le_mul h1 h1 h5 (h5.trans h1)
    linarith
  exact ⟨x', hnext v hc.prop.2.1 h2 h3 ▸ hc, h1⟩

namespace Small

variable {R : ℕ} {a b : ℝ} (S : Small R a b)
include S

/-- The path straight to the edge `b = 1/2`. -/
lemma reaches_half (hz : (a, b) ∉ circleUnion R) (h1 : 1 / 4 ≤ b) (h2 : 1 / 2 ≤ a + b)
    (h3 : a ≤ b) : Reaches R (a, b) := by
  have ha0 := S.a0
  have ha1 := S.a1
  have hb0 := S.b0
  have hb1 := S.b1
  have hne := ne_of_notMem_circleUnion hz
  have hpair : ∀ x ∈ folded a, ∀ n : ℕ, x ^ 2 + (b + n) ^ 2 ≤ (R : ℝ) ^ 2 →
      x ^ 2 + (1 - b + n) ^ 2 < (R : ℝ) ^ 2 := by
    intro x hx n h
    refine lt_of_le_of_ne ?_ (hne x hx _ (one_sub_add_mem_folded b (by linarith) n))
    by_contra! hout
    have hnext : ∀ v ∈ folded b, b + n ≤ v → v < 1 - b + n → v = b + n := by
      intro v hv h4 h5
      obtain ⟨k, rfl | rfl⟩ := folded_cases hb0.le (by linarith) hv
      · have h6 : (k : ℝ) < n + 1 := by linarith
        have h7 : k < n + 1 := by exact_mod_cast h6
        have h8 : (n : ℝ) ≤ k := by linarith
        have h9 : n ≤ k := by exact_mod_cast h8
        rw [show k = n by omega]
      · have h6 : (k : ℝ) < n := by linarith
        have h7 : k < n := by exact_mod_cast h6
        have h8 : (k : ℝ) + 1 ≤ n := by exact_mod_cast h7
        linarith
    obtain ⟨x', hc, -⟩ := exists_corner_at (ρ := (R : ℝ)) hx (add_mem_folded b hb0.le n)
      (by linarith) hnext h hout
    exact S.no_low_corner_half h1 h2 h3 hc
  refine reaches_of_curve (fun t => (a, 1 / 2 - t * (1 / 2 - b))) (by fun_prop) (by simp) ?_ ?_
  · refine ⟨⟨⟨ha0.le, ha1.le⟩, by norm_num⟩, fun h => ?_⟩
    have := h.2.2
    simp at this
  · intro t ht0 ht1
    have h4 : 0 < t * (1 / 2 - b) := mul_pos ht0 (by linarith)
    have h5 : t * (1 / 2 - b) ≤ 1 / 2 - b := by nlinarith
    refine ⟨⟨⟨ha0, ha1⟩, by simp only; linarith, by simp only; linarith⟩, notMem_circleUnion ?_⟩
    intro x hx y hy he
    obtain ⟨n, hn⟩ := folded_cases (by linarith) (by linarith) hy
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h6 : b + n ≤ y ∧ y ≤ 1 - b + n := by
      rcases hn with rfl | rfl <;> constructor <;> linarith
    have h7 := hpair x hx n (by nlinarith)
    nlinarith

/-- The values of the folded distances to `b` between `n + 1 - b` and `n + 1 + b`. -/
lemma pair_zero (h2 : a + b ≤ 1 / 2) (h1 : b ≤ a) (n : ℕ) :
    ∀ v ∈ folded b, 1 - b + n ≤ v → v < b + (n + 1) → v = 1 - b + n := by
  have ha0 := S.a0
  have hb0 := S.b0
  intro v hv h4 h5
  obtain ⟨k, rfl | rfl⟩ := folded_cases hb0.le (by linarith) hv
  · have h6 : (k : ℝ) < n + 1 := by linarith
    have h7 : k < n + 1 := by exact_mod_cast h6
    have h8 : (k : ℝ) ≤ n := by exact_mod_cast (by omega : k ≤ n)
    linarith
  · have h6 : (k : ℝ) < n + 1 := by linarith
    have h7 : k < n + 1 := by exact_mod_cast h6
    have h8 : (n : ℝ) ≤ k := by linarith
    have h9 : n ≤ k := by exact_mod_cast h8
    rw [show k = n by omega]

/-- Columns other than `R - a` are at most `R - 1 + a`. -/
lemma col_le {A x : ℝ} (hA0 : 0 < A) (hA1 : A < 1 / 2) (hx : x ∈ folded A) (hxR : x ≤ R)
    (hne : x ≠ R - A) : ∃ i : ℕ, i + 1 ≤ R ∧ (x = A + i ∨ (1 ≤ i ∧ x = i - A)) := by
  obtain ⟨m, rfl | rfl⟩ := folded_cases hA0.le (by linarith) hx
  · have h1 : (m : ℝ) < R := by linarith
    exact ⟨m, by exact_mod_cast h1, Or.inl rfl⟩
  · have h1 : (m : ℝ) < R := by linarith
    have h2 : m < R := by exact_mod_cast h1
    refine ⟨m + 1, ?_, Or.inr ⟨by omega, by push_cast; ring⟩⟩
    rcases (Nat.succ_le_of_lt h2).eq_or_lt with h3 | h3
    · refine absurd ?_ hne
      rw [← h3]; push_cast; ring
    · exact h3

/-- The path straight to the edge `b = 0`, when no pair is split. -/
lemma reaches_zero (hz : (a, b) ∉ circleUnion R) (h1 : b ≤ a) (h2 : a + b ≤ 1 / 2)
    (hpair : ∀ x ∈ folded a, ∀ n : ℕ, x ^ 2 + (1 - b + n) ^ 2 ≤ (R : ℝ) ^ 2 →
      x ^ 2 + (b + (n + 1)) ^ 2 ≤ (R : ℝ) ^ 2) : Reaches R (a, b) := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast S.hR
  have ha0 := S.a0
  have ha1 := S.a1
  have hb0 := S.b0
  have hb1 := S.b1
  have hne := ne_of_notMem_circleUnion hz
  refine reaches_of_curve (fun t => (a, t * b)) (by fun_prop) (by simp) ?_ ?_
  · refine ⟨⟨⟨ha0.le, ha1.le⟩, by norm_num⟩, fun h => ?_⟩
    have := h.2.1
    simp at this
  intro t ht0 ht1
  have h4 : 0 < t * b := mul_pos ht0 hb0
  have h5 : t * b ≤ b := by nlinarith
  refine ⟨⟨⟨ha0, ha1⟩, h4, by simp only; linarith⟩, notMem_circleUnion ?_⟩
  intro x hx y hy he
  have hx0 := folded_nonneg hx
  have key : ∀ n : ℕ, 1 - b + n ≤ y → y ≤ b + (n + 1) → False := by
    intro n h6 h7
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    have h8 := hpair x hx n (by nlinarith)
    have h9 := hne x hx _ (add_mem_folded b hb0.le (n + 1))
    push_cast at h9
    exact h9 (le_antisymm h8 (by nlinarith))
  obtain ⟨n, rfl | rfl⟩ := folded_cases h4.le (by linarith) hy
  · rcases n with _ | n
    · push_cast at he
      have hxR : x ≤ R := abs_le_of_sq_le_sq' (by nlinarith) (by linarith) |>.2
      have h6 : x ≤ R - a := by
        by_cases h7 : x = R - a
        · exact h7.le
        · obtain ⟨i, hi, h8 | ⟨-, h8⟩⟩ := S.col_le ha0 ha1 hx hxR h7
          all_goals
            have hi' : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
            linarith
      have h7 := hne x hx b (by simpa using add_mem_folded b hb0.le 0)
      apply h7
      nlinarith
    · push_cast at key
      exact key n (by push_cast; linarith) (by push_cast; linarith)
  · exact key n (by linarith) (by linarith)

set_option maxHeartbeats 2000000 in
/-- The path between the circles about `(R, k)` and `(R, -k)`, when the pair `k ± b` is split in the
column `R - a`. -/
lemma reaches_between (hz : (a, b) ∉ circleUnion R) (h1 : b ≤ a) (h2 : a + b ≤ 1 / 2) {n₀ : ℕ}
    (hin₀ : (R - a) ^ 2 + (1 - b + n₀) ^ 2 ≤ (R : ℝ) ^ 2)
    (hout₀ : (R : ℝ) ^ 2 < (R - a) ^ 2 + (b + (n₀ + 1)) ^ 2) : Reaches R (a, b) := by
  have hR : (1 : ℝ) ≤ R := by exact_mod_cast S.hR
  have ha0 := S.a0
  have ha1 := S.a1
  have hb0 := S.b0
  have hb1 := S.b1
  have hne := ne_of_notMem_circleUnion hz
  have hRa : R - a ∈ folded a := by
    have h3 := one_sub_add_mem_folded a (by linarith) (R - 1)
    rw [Nat.cast_sub S.hR] at h3
    convert h3 using 1; push_cast; ring
  set k : ℝ := n₀ + 1 with hk
  have hk1 : 1 ≤ k := by rw [hk]; linarith [Nat.cast_nonneg (α := ℝ) n₀]
  have hin₀ : (R - a) ^ 2 + (k - b) ^ 2 < (R : ℝ) ^ 2 := by
    refine lt_of_le_of_ne (by rw [hk]; linarith) ?_
    have := hne _ hRa _ (one_sub_add_mem_folded b (by linarith) n₀)
    rwa [show 1 - b + (n₀ : ℝ) = k - b by rw [hk]; ring] at this
  have hout₀ : (R : ℝ) ^ 2 < (R - a) ^ 2 + (k + b) ^ 2 := by linarith
  -- `k² < R`
  have hkR : k ≤ R := by
    by_contra! h
    have h3 : (R : ℝ) < n₀ + 1 := h
    have h4 : R < n₀ + 1 := by exact_mod_cast h3
    have h5 : (R : ℝ) ≤ n₀ := by exact_mod_cast (by omega : R ≤ n₀)
    have h6 := pow_le_pow_left₀ (by linarith) (show (R : ℝ) ≤ k - b by linarith) 2
    linarith [sq_nonneg ((R : ℝ) - a)]
  have hksq : k ^ 2 ≤ R - 1 := by
    have h3 : k ^ 2 < R := by
      have e1 := mul_le_mul_of_nonneg_right hkR hb0.le
      have e2 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * R by linarith)
      have e3 := pow_pos ha0 2
      have e4 := pow_pos hb0 2
      linarith
    have h4 : (n₀ + 1) ^ 2 < R := by
      have : (((n₀ + 1) ^ 2 : ℕ) : ℝ) < R := by push_cast; exact h3
      exact_mod_cast this
    have h5 : (((n₀ + 1) ^ 2 + 1 : ℕ) : ℝ) ≤ R := by exact_mod_cast h4
    push_cast at h5
    linarith
  have hkR1 : k + 1 ≤ R := by linarith [le_self_pow₀ hk1 two_ne_zero]
  -- apart from the column `R - a`, no pair is split
  have hpair : ∀ (i N : ℕ) (x : ℝ), i + 1 ≤ R → (x = a + i ∨ x = i - a) → x ∈ folded a →
      x ^ 2 + (N + 1 - b) ^ 2 < (R : ℝ) ^ 2 → x ^ 2 + (N + 1 + b) ^ 2 < (R : ℝ) ^ 2 := by
    intro i N x hi hxi hx hlow
    have hi' : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
    have hx0 := folded_nonneg hx
    have h3 := hne x hx _ (add_mem_folded b hb0.le (N + 1))
    rw [show b + ((N + 1 : ℕ) : ℝ) = N + 1 + b by push_cast; ring] at h3
    refine lt_of_le_of_ne ?_ h3
    by_contra! hup
    obtain ⟨x', hc, hxx'⟩ := exists_corner_at (ρ := (R : ℝ)) (y' := b + (N + 1)) hx
      (one_sub_add_mem_folded b (by linarith) N) (by linarith) (S.pair_zero h2 h1 N)
      (by linarith) (by linarith)
    obtain ⟨rfl, -⟩ := S.low_corner_zero h1 h2 hc
    have h4 := hc.prop.2.2
    have h5 := corner_out_up hc (add_mem_folded b hb0.le (N + 1)) (by push_cast; linarith)
    simp only at h4
    push_cast at h5
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    -- the split pair is the one at `k`
    have h6 : (N : ℝ) + 1 - b < k + b := by
      by_contra! h
      have := pow_le_pow_left₀ (by linarith) h 2
      linarith
    have h7 : k - b < N + 1 + b := by
      by_contra! h
      have := pow_le_pow_left₀ (by linarith) h 2
      linarith
    have h8 : (N : ℝ) < n₀ + 1 := by linarith
    have h9 : (n₀ : ℝ) < N + 1 := by linarith
    have h10 : N < n₀ + 1 := by exact_mod_cast h8
    have h11 : n₀ < N + 1 := by exact_mod_cast h9
    have h12 : (N : ℝ) = n₀ := by exact_mod_cast (by omega : N = n₀)
    rw [h12, ← hk] at hup
    have h13 : x ≤ R - 1 + a := by rcases hxi with h | h <;> linarith
    have h14 : 2 * b * (2 * k) ≤ (1 - 2 * a) * (2 * R - 1) :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
    have h15 := pow_le_pow_left₀ hx0 h13 2
    linarith
  -- the curve
  set u : ℝ := Real.sqrt (2 * R * a - a ^ 2) - k with hu
  have hw2 : 0 ≤ 2 * R * a - a ^ 2 := by linarith [mul_nonneg ha0.le (show 0 ≤ 2 * R - a by linarith)]
  have hR2 : (R : ℝ) ≤ R ^ 2 := le_self_pow₀ hR two_ne_zero
  have hw1 : (k + u) ^ 2 = 2 * R * a - a ^ 2 := by
    rw [hu, add_sub_cancel, Real.sq_sqrt hw2]
  have hw0 : 0 ≤ k + u := by rw [hu, add_sub_cancel]; exact Real.sqrt_nonneg _
  clear_value u
  have hub : -b < u ∧ u < b := by
    constructor
    · by_contra! h
      have := pow_le_pow_left₀ hw0 (show k + u ≤ k - b by linarith) 2
      linarith
    · by_contra! h
      have := pow_le_pow_left₀ (by linarith) (show k + b ≤ k + u by linarith) 2
      linarith
  have hsq : ∀ t, 0 ≤ t → t ≤ 1 → (k + t * u) ^ 2 < R - 1 / 4 ∧ 0 < k + t * u := by
    intro t ht0 ht1
    have h3 : -b ≤ t * u ∧ t * u ≤ b := by
      have e1 := mul_le_mul_of_nonneg_left hub.1.le ht0
      have e2 := mul_le_mul_of_nonneg_left hub.2.le ht0
      have e3 := mul_le_mul_of_nonneg_right ht1 hb0.le
      constructor <;> linarith
    refine ⟨?_, by linarith [h3.1]⟩
    have h4 : (k + u) ^ 2 < R - 1 / 4 := by
      have := mul_pos (show 0 < 1 / 2 - a by linarith) (show 0 < 2 * R - 1 / 2 - a by linarith)
      rw [hw1]; linarith
    rcases le_total 0 u with h5 | h5
    · have : t * u ≤ u := by nlinarith
      have := pow_le_pow_left₀ (by linarith [h3.1]) (show k + t * u ≤ k + u by linarith) 2
      linarith
    · have : t * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 h5
      have := pow_le_pow_left₀ (by linarith [h3.1]) (show k + t * u ≤ k by linarith) 2
      linarith
  let A : ℝ → ℝ := fun t => R - Real.sqrt (R ^ 2 - (k + t * u) ^ 2)
  have hA : ∀ t, 0 ≤ t → t ≤ 1 → 0 < A t ∧ A t < 1 / 2 ∧ 2 * R * A t - A t ^ 2 = (k + t * u) ^ 2 := by
    intro t ht0 ht1
    obtain ⟨h3, h4⟩ := hsq t ht0 ht1
    have h5 : 0 ≤ (R : ℝ) ^ 2 - (k + t * u) ^ 2 := by linarith
    have h6 := Real.sq_sqrt h5
    have h7 := Real.sqrt_nonneg ((R : ℝ) ^ 2 - (k + t * u) ^ 2)
    set s := Real.sqrt ((R : ℝ) ^ 2 - (k + t * u) ^ 2) with hs
    refine ⟨?_, ?_, ?_⟩
    · show 0 < R - s
      have : 0 < (k + t * u) ^ 2 := pow_pos h4 2
      have := lt_of_pow_lt_pow_left₀ 2 (by linarith) (show s ^ 2 < (R : ℝ) ^ 2 by linarith)
      linarith
    · show R - s < 1 / 2
      have := lt_of_pow_lt_pow_left₀ 2 h7 (show ((R : ℝ) - 1 / 2) ^ 2 < s ^ 2 by linarith)
      linarith
    · show 2 * R * (R - s) - (R - s) ^ 2 = _
      linear_combination -h6
  have hA1 : A 1 = a := by
    show R - Real.sqrt (R ^ 2 - (k + 1 * u) ^ 2) = a
    rw [one_mul, hw1, show (R : ℝ) ^ 2 - (2 * R * a - a ^ 2) = (R - a) ^ 2 by ring,
      Real.sqrt_sq (by linarith)]
    ring
  refine reaches_of_curve (fun t => (A t, t * b)) (Continuous.continuousOn (by fun_prop))
    (by simp [hA1]) ?_ ?_
  · obtain ⟨h3, h4, -⟩ := hA 0 le_rfl zero_le_one
    refine ⟨⟨⟨h3.le, h4.le⟩, by norm_num⟩, fun h => ?_⟩
    have := h.2.1
    simp at this
  intro t ht0 ht1
  obtain ⟨hA0, hAh, hAw⟩ := hA t ht0.le ht1
  obtain ⟨-, hwpos⟩ := hsq t ht0.le ht1
  have hv0 : 0 < t * b := mul_pos ht0 hb0
  have hvb : t * b ≤ b := mul_le_of_le_one_left hb0.le ht1
  refine ⟨⟨⟨hA0, hAh⟩, hv0, by simp only; linarith⟩, notMem_circleUnion ?_⟩
  set A' := A t with hA'
  intro x hx y hy he
  have hx0 := folded_nonneg hx
  have hy0 := folded_nonneg hy
  have htu : -(t * b) < t * u ∧ t * u < t * b := by
    have e1 := mul_lt_mul_of_pos_left hub.1 ht0
    have e2 := mul_lt_mul_of_pos_left hub.2 ht0
    constructor <;> linarith
  have hcirc : (R - A') ^ 2 + (k + t * u) ^ 2 = (R : ℝ) ^ 2 := by rw [← hAw]; ring
  -- the height is `K ± t b` for a natural number `K`
  obtain ⟨K, hK⟩ : ∃ K : ℕ, y = K + t * b ∨ (1 ≤ K ∧ y = K - t * b) := by
    obtain ⟨n, h | h⟩ := folded_cases hv0.le (by linarith) hy
    · exact ⟨n, Or.inl (by rw [h]; ring)⟩
    · exact ⟨n + 1, Or.inr ⟨by omega, by rw [h]; push_cast; ring⟩⟩
  by_cases hcol : x = R - A'
  · -- the column of the split pair
    have h3 : y = k + t * u := by
      rw [hcol] at he
      have : y ^ 2 = (k + t * u) ^ 2 := by linarith
      exact (pow_left_inj₀ hy0 hwpos.le two_ne_zero).1 this
    have h4 : (K : ℝ) < n₀ + 2 ∧ (n₀ : ℝ) < K := by
      rcases hK with h | ⟨-, h⟩ <;> constructor <;> linarith [htu.1, htu.2]
    have h5 : K < n₀ + 2 := by exact_mod_cast h4.1
    have h6 : n₀ < K := by exact_mod_cast h4.2
    have h7 : (K : ℝ) = k := by rw [hk]; exact_mod_cast (by omega : K = n₀ + 1)
    rcases hK with h | ⟨-, h⟩ <;> linarith [htu.1, htu.2]
  have hxR : x ≤ R := abs_le_of_sq_le_sq' (by linarith [sq_nonneg y]) (by linarith) |>.2
  obtain ⟨i, hi, hxi⟩ := S.col_le hA0 hAh hx hxR hcol
  have hi' : (i : ℝ) + 1 ≤ R := by exact_mod_cast hi
  have hi0 : (0 : ℝ) ≤ i := Nat.cast_nonneg _
  -- the column is shorter than `R - A'`, so `k ≤ K`
  have hxlt : x < R - A' := by rcases hxi with h | ⟨-, h⟩ <;> linarith
  have hylt : k + t * u < y := by
    have h3 := pow_lt_pow_left₀ hxlt hx0 two_ne_zero
    exact lt_of_pow_lt_pow_left₀ 2 hy0 (by linarith)
  have hKk : k ≤ K := by
    have h3 : (n₀ : ℝ) < K := by rcases hK with h | ⟨-, h⟩ <;> linarith [htu.1, htu.2]
    have h4 : n₀ < K := by exact_mod_cast h3
    rw [hk]; exact_mod_cast h4
  obtain ⟨N, rfl⟩ : ∃ N, K = N + 1 := ⟨K - 1, by
    have h3 : (1 : ℝ) ≤ K := hk1.trans hKk
    have h4 : 1 ≤ K := by exact_mod_cast h3
    omega⟩
  push_cast at hKk hK
  have hylow : (N : ℝ) + 1 - t * b ≤ y := by rcases hK with h | ⟨-, h⟩ <;> linarith
  have hyup : y ≤ (N : ℝ) + 1 + t * b := by rcases hK with h | ⟨-, h⟩ <;> linarith
  -- how far the first coordinate moves
  set D := A' - a with hD
  have hDw : D * (2 * R - A' - a) = (1 - t) * (-u) * (2 * k + (1 + t) * u) := by
    rw [hD]; linear_combination hAw + hw1
  have ht' : 0 ≤ 1 - t := by linarith
  have hb2 : 0 ≤ (1 + t) * b := by positivity
  have hb3 : (1 + t) * b ≤ 1 := by linarith
  have hu3 : (1 + t) * (-b) ≤ (1 + t) * u := mul_le_mul_of_nonneg_left hub.1.le (by linarith)
  have hu3' : (1 + t) * u ≤ (1 + t) * b := mul_le_mul_of_nonneg_left hub.2.le (by linarith)
  have hu4 : 0 ≤ 2 * k + (1 + t) * u := by linarith
  have hDsign : 0 < D → u < 0 := by
    intro h3
    by_contra! h4
    have h5 : 0 < D * (2 * R - A' - a) := mul_pos h3 (by linarith)
    have h6 : 0 ≤ (1 - t) * u * (2 * k + (1 + t) * u) :=
      mul_nonneg (mul_nonneg ht' h4) hu4
    linarith
  have hDsign' : D < 0 → 0 < u := by
    intro h3
    by_contra! h4
    have h5 : D * (2 * R - A' - a) < 0 := mul_neg_of_neg_of_pos h3 (by linarith)
    have h6 : 0 ≤ (1 - t) * (-u) * (2 * k + (1 + t) * u) :=
      mul_nonneg (mul_nonneg ht' (by linarith)) hu4
    linarith
  -- the case of a pair that starts inside the disk, and of one that starts outside
  have finish : ∀ x₀ ∈ folded a, (x₀ = a + i ∨ x₀ = i - a) →
      (x ^ 2 - x₀ ^ 2 ≤ (1 - t) * b * (2 * (N + 1) + (1 + t) * b)) →
      ((R : ℝ) ^ 2 < x₀ ^ 2 + (N + 1 - b) ^ 2 →
        x₀ ^ 2 - x ^ 2 ≤ (1 - t) * b * (2 * (N + 1) - (1 + t) * b)) → False := by
    intro x₀ hx₀ hx₀i h3 h4
    have h5 := hne x₀ hx₀ _ (one_sub_add_mem_folded b (by linarith) N)
    rw [show 1 - b + (N : ℝ) = N + 1 - b by ring] at h5
    rcases lt_or_gt_of_ne h5 with h6 | h6
    · have h7 := hpair i N x₀ hi hx₀i hx₀ h6
      have h8 := pow_le_pow_left₀ hy0 hyup 2
      linarith
    · have h7 := h4 h6
      have h8 := pow_le_pow_left₀ (by linarith [Nat.cast_nonneg (α := ℝ) N]) hylow 2
      linarith
  have hcolmem : a + i ∈ folded a := add_mem_folded a ha0.le i
  rcases hxi with rfl | ⟨hi1, rfl⟩
  · refine finish (a + i) hcolmem (Or.inl rfl) ?_ ?_
    · have e : (A' + i) ^ 2 - (a + i) ^ 2 = D * (2 * i + A' + a) := by rw [hD]; ring
      rw [e]
      have hr : 0 ≤ (1 - t) * b * (2 * (N + 1) + (1 + t) * b) := by positivity
      rcases le_or_gt D 0 with h3 | h3
      · exact (mul_nonpos_of_nonpos_of_nonneg h3 (by linarith)).trans hr
      · have hu0 := hDsign h3
        have h4 : D * (2 * i + A' + a) ≤ D * (2 * R - A' - a) :=
          mul_le_mul_of_nonneg_left (by linarith) h3.le
        have h5 : (-u) * (2 * k + (1 + t) * u) ≤ b * (2 * (N + 1) + (1 + t) * b) :=
          mul_le_mul (by linarith [hub.1]) (by linarith) hu4 hb0.le
        have h6 := mul_le_mul_of_nonneg_left h5 ht'
        linarith
    · intro hout
      have e : (a + i) ^ 2 - (A' + i) ^ 2 = (-D) * (2 * i + A' + a) := by rw [hD]; ring
      rw [e]
      -- the pair is above the one at `k`
      have hNk : k + 1 ≤ N + 1 := by
        have h3 : (n₀ : ℝ) + 1 ≤ N + 1 := hKk
        have h4 : (n₀ : ℝ) ≤ N := by linarith
        have h5 : n₀ ≤ N := by exact_mod_cast h4
        rcases h5.eq_or_lt with h6 | h6
        · exfalso
          have h7 : (N : ℝ) + 1 = k := by rw [hk, h6]
          rw [h7] at hout
          have h8 := pow_le_pow_left₀ (by linarith) (show a + i ≤ R - a by linarith) 2
          linarith
        · have : (n₀ : ℝ) + 1 ≤ N := by exact_mod_cast h6
          rw [hk]; linarith
      have hr : 0 ≤ (1 - t) * b * (2 * (N + 1) - (1 + t) * b) :=
        mul_nonneg (mul_nonneg ht' hb0.le) (by linarith)
      rcases le_or_gt 0 D with h3 | h3
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hr
      · have hu0 := hDsign' h3
        have h4 : (-D) * (2 * i + A' + a) ≤ (-D) * (2 * R - A' - a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h5 : u * (2 * k + (1 + t) * u) ≤ b * (2 * (N + 1) - (1 + t) * b) :=
          mul_le_mul hub.2.le (by linarith) hu4 hb0.le
        have h6 := mul_le_mul_of_nonneg_left h5 ht'
        linarith
  · have hi1' : (1 : ℝ) ≤ i := by exact_mod_cast hi1
    have hmem : (i : ℝ) - a ∈ folded a := by
      have h3 := one_sub_add_mem_folded a (by linarith) (i - 1)
      rw [Nat.cast_sub hi1] at h3
      convert h3 using 1; push_cast; ring
    refine finish (i - a) hmem (Or.inr rfl) ?_ ?_
    · have e : (i - A') ^ 2 - (i - a) ^ 2 = (-D) * (2 * i - A' - a) := by rw [hD]; ring
      rw [e]
      have hr : 0 ≤ (1 - t) * b * (2 * (N + 1) + (1 + t) * b) := by positivity
      rcases le_or_gt 0 D with h3 | h3
      · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)).trans hr
      · have hu0 := hDsign' h3
        have h4 : (-D) * (2 * i - A' - a) ≤ (-D) * (2 * R - A' - a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
        have h5 : u * (2 * k + (1 + t) * u) ≤ b * (2 * (N + 1) + (1 + t) * b) :=
          mul_le_mul hub.2.le (by linarith) hu4 hb0.le
        have h6 := mul_le_mul_of_nonneg_left h5 ht'
        linarith
    · intro _
      have e : (i - a) ^ 2 - (i - A') ^ 2 = D * (2 * i - A' - a) := by rw [hD]; ring
      rw [e]
      have hr : 0 ≤ (1 - t) * b * (2 * (N + 1) - (1 + t) * b) :=
        mul_nonneg (mul_nonneg ht' hb0.le) (by linarith)
      rcases le_or_gt D 0 with h3 | h3
      · exact (mul_nonpos_of_nonpos_of_nonneg h3 (by linarith)).trans hr
      · have hu0 := hDsign h3
        have h4 : D * (2 * i - A' - a) ≤ D * (2 * R - A' - a) :=
          mul_le_mul_of_nonneg_left (by linarith) h3.le
        have h5 : (-u) * (2 * k + (1 + t) * u) ≤ b * (2 * (N + 1) - (1 + t) * b) := by
          have h7 : 0 ≤ (b + u) * (2 * k - (1 + t) * (b - u)) :=
            mul_nonneg (by linarith [hub.1]) (by linarith [hub.1])
          have h8 : b * (2 * k) ≤ b * (2 * (N + 1)) := mul_le_mul_of_nonneg_left (by linarith) hb0.le
          linarith
        have h6 := mul_le_mul_of_nonneg_left h5 ht'
        linarith

/-- The case in which `b` is at least as near to `{0, 1/2}` as `a` is. -/
lemma reaches_of_le (hz : (a, b) ∉ circleUnion R)
    (h : min b (1 / 2 - b) ≤ min a (1 / 2 - a)) : Reaches R (a, b) := by
  have h1 := h.trans (min_le_left _ _)
  have h2 := h.trans (min_le_right _ _)
  rcases le_total b (1 / 4) with hb | hb
  · rw [min_eq_left (by linarith)] at h1 h2
    by_cases hp : ∀ x ∈ folded a, ∀ n : ℕ, x ^ 2 + (1 - b + n) ^ 2 ≤ (R : ℝ) ^ 2 →
        x ^ 2 + (b + (n + 1)) ^ 2 ≤ (R : ℝ) ^ 2
    · exact S.reaches_zero hz h1 (by linarith) hp
    · push Not at hp
      obtain ⟨x, hx, n, h3, h4⟩ := hp
      obtain ⟨x', hc, -⟩ := exists_corner_at hx (one_sub_add_mem_folded b (by linarith) n)
        (by linarith [S.b0]) (S.pair_zero (by linarith) h1 n) h3 h4
      obtain ⟨rfl, -⟩ := S.low_corner_zero h1 (by linarith) hc
      have h5 := corner_out_up hc (add_mem_folded b S.b0.le (n + 1)) (by push_cast; linarith [S.b0])
      push_cast at h5
      exact S.reaches_between hz h1 (by linarith) hc.prop.2.2 h5
  · rw [min_eq_right (by linarith)] at h1 h2
    exact S.reaches_half hz hb (by linarith) (by linarith)

end Small

lemma mem_circleUnion_swap {R : ℕ} {a b : ℝ} (h : (b, a) ∈ circleUnion R) : (a, b) ∈ circleUnion R := by
  obtain ⟨p, hp⟩ := Set.mem_iUnion.1 h
  refine Set.mem_iUnion.2 ⟨p.swap, ?_⟩
  have hp : ((p.1 : ℝ) - b) ^ 2 + ((p.2 : ℝ) - a) ^ 2 = (R : ℝ) ^ 2 := hp
  show ((p.2 : ℝ) - a) ^ 2 + ((p.1 : ℝ) - b) ^ 2 = (R : ℝ) ^ 2
  linarith

end MinCells

open MinCells in
/-- For every integer `R ≥ 1`, every open `2`-cell of the arrangement in `Ω` that attains the global
minimum rank `2R - round(√2 R)` touches `∂Ω`: its closure meets `∂Ω`. -/
theorem minimising_cell_touches_boundary (K : Type*) [Field K] {R : ℕ} (hR : 1 ≤ R)
    {F : Set (ℝ × ℝ)} (hF : isOpenCellOmega R F)
    (hmin : ∃ z ∈ F, (disk K (R : ℝ) z.1 z.2).eRank =
      ((2 * R - (round (Real.sqrt 2 * (R : ℝ))).toNat : ℕ) : ℕ∞)) :
    (closure F ∩ omegaBoundary).Nonempty := by
  obtain ⟨⟨a, b⟩, hzF, hz⟩ := hmin
  obtain ⟨z₀, hz₀, rfl⟩ := hF
  obtain ⟨⟨⟨ha0, ha1⟩, hb0, hb1⟩, hcirc⟩ := connectedComponentIn_subset _ _ hzF
  simp only at ha0 ha1 hb0 hb1
  have hsmall : ((corners (R : ℝ) a b).ncard : ℝ) < 2 * R - Real.sqrt 2 * R + 1 / 2 := by
    rw [eRank_disk] at hz
    have h1 : (corners (R : ℝ) a b).ncard = 2 * R - (round (Real.sqrt 2 * (R : ℝ))).toNat := by
      exact_mod_cast hz
    have h2 := sub_half_lt_round (Real.sqrt 2 * (R : ℝ))
    have h3 := round_le_add_half (Real.sqrt 2 * (R : ℝ))
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    have h4 : Real.sqrt 2 < 3 / 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have h5 : 1 ≤ Real.sqrt 2 := by rw [Real.one_le_sqrt]; norm_num
    have h6 : (0 : ℝ) ≤ round (Real.sqrt 2 * (R : ℝ)) := by nlinarith
    obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (by exact_mod_cast h6 : 0 ≤ round (Real.sqrt 2 * (R : ℝ)))
    rw [hr] at h1 h2 h3
    rw [Int.toNat_natCast] at h1
    simp only [Int.cast_natCast] at h2 h3
    have h7 : r ≤ 2 * R := by
      have : (r : ℝ) ≤ 2 * R := by nlinarith
      exact_mod_cast this
    rw [h1, Nat.cast_sub h7]
    push_cast
    linarith
  have hreach : Reaches R (a, b) := by
    rcases le_total (min b (1 / 2 - b)) (min a (1 / 2 - a)) with h | h
    · exact Small.reaches_of_le ⟨hR, ha0, ha1, hb0, hb1, hsmall⟩ hcirc h
    · exact (Small.reaches_of_le ⟨hR, hb0, hb1, ha0, ha1, by rwa [ncard_corners_swap]⟩
        (fun h' => hcirc (mem_circleUnion_swap h')) h).swap
  obtain ⟨S, h1, h2, h3, w, h4, h5⟩ := hreach
  refine ⟨w, closure_mono ?_ h5, h4⟩
  rw [connectedComponentIn_eq hzF]
  exact h1.subset_connectedComponentIn h2 h3

end LatticeDisk
