import LatticeDisk.Extremes.Min

/-!
# Counting corners through a unit sublattice

The tools for the theorem that every minimising cell touches `∂Ω`. A set of folded points no two of
which have a common upper bound in the disk is at most as large as the set of corners
(`card_le_ncard_corners`). The maximal points of a unit sublattice `(cx + ℕ) × (cy + ℕ)` form such a
set, and `staircase_card` bounds their number below.
-/

namespace LatticeDisk

namespace MinCells

/-! ### Staircases in `ℕ × ℕ` -/

section Staircase

variable (In : ℕ → ℕ → Prop) [DecidableRel In]

/-- The maximal points of `In` in the box `[0, B]²`. -/
def stairs (B : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (B + 1) ×ˢ Finset.range (B + 1)).filter fun p =>
    In p.1 p.2 ∧ ¬ In (p.1 + 1) p.2 ∧ ¬ In p.1 (p.2 + 1)

variable {In} {B : ℕ}

lemma mem_stairs (hB : ∀ m n, In m n → m ≤ B ∧ n ≤ B) {m n : ℕ} :
    (m, n) ∈ stairs In B ↔ In m n ∧ ¬ In (m + 1) n ∧ ¬ In m (n + 1) := by
  simp only [stairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Nat.lt_succ_iff]
  exact ⟨fun h => h.2, fun h => ⟨hB _ _ h.1, h⟩⟩

/-- A bounded down-set of `ℕ²` that is convex along anti-diagonals, with `i₀ + 1` nonempty columns,
`j₀ + 1` nonempty rows and coordinate sums at most `M`, has at least `i₀ + j₀ + 1 - M` maximal
points. -/
theorem staircase_card (hdown : ∀ m n m' n', m' ≤ m → n' ≤ n → In m n → In m' n')
    (hB : ∀ m n, In m n → m ≤ B ∧ n ≤ B)
    (hconv : ∀ m n k, In m (n + (k + 1)) → In (m + (k + 1)) n →
      In (m + 1) (n + k) ∧ In (m + k) (n + 1))
    {i₀ j₀ M : ℕ} (hi : In i₀ 0) (hj : In 0 j₀) (hM : ∀ m n, In m n → m + n ≤ M) :
    i₀ + j₀ + 1 ≤ (stairs In B).card + M := by
  classical
  -- column heights
  let h : ℕ → ℕ := fun m => Nat.findGreatest (In m) B
  have h_spec : ∀ m, In m 0 → In m (h m) := fun m hm =>
    Nat.findGreatest_spec (P := In m) (Nat.zero_le B) hm
  have h_le : ∀ m n, In m n → n ≤ h m := fun m n hmn => Nat.le_findGreatest (hB m n hmn).2 hmn
  -- the last nonempty column
  let i₁ := Nat.findGreatest (fun m => In m 0) B
  have hi₁ : In i₁ 0 := Nat.findGreatest_spec (P := fun m => In m 0) (hB _ _ hi).1 hi
  have hi₁' : ∀ m, In m 0 → m ≤ i₁ := fun m hm => Nat.le_findGreatest (hB _ _ hm).1 hm
  have hcol : ∀ m, m ≤ i₁ → In m 0 := fun m hm => hdown _ _ _ _ hm le_rfl hi₁
  have hanti : ∀ m m', m ≤ m' → m' ≤ i₁ → h m' ≤ h m := fun m m' h1 h2 =>
    h_le _ _ (hdown _ _ _ _ h1 le_rfl (h_spec _ (hcol _ h2)))
  -- a column with the largest coordinate sum
  obtain ⟨m₀, hm₀, hmax⟩ := Finset.exists_max_image (Finset.range (i₁ + 1)) (fun m => m + h m)
    ⟨0, by simp⟩
  simp only [Finset.mem_range, Nat.lt_succ_iff] at hm₀ hmax
  -- heights drop by at most one before `m₀` and at least one after it
  have hflat : ∀ m, m < m₀ → h m ≤ h (m + 1) + 1 := by
    intro m hm
    by_contra! hlt
    have h1 := hmax m (by omega)
    obtain ⟨k, rfl⟩ : ∃ k, m₀ = m + (k + 1) := ⟨m₀ - m - 1, by omega⟩
    obtain ⟨n, hn⟩ : ∃ n, h m = n + (k + 1) ∨ h m ≤ k := by
      rcases le_or_gt (h m) k with h2 | h2
      · exact ⟨0, Or.inr h2⟩
      · exact ⟨h m - (k + 1), Or.inl (by omega)⟩
    rcases hn with hn | hn
    · have h2 : In m (n + (k + 1)) := hn ▸ h_spec m (hcol _ (by omega))
      have h3 : In (m + (k + 1)) n :=
        hdown _ _ _ _ le_rfl (by omega) (h_spec _ (hcol _ hm₀))
      have := h_le _ _ (hconv m n k h2 h3).1
      omega
    · -- shorten the anti-diagonal to end at height `0`
      obtain ⟨l, hl⟩ : ∃ l, h m = l + 1 := ⟨h m - 1, by omega⟩
      have h2 : In m (0 + (l + 1)) := by rw [zero_add, ← hl]; exact h_spec m (hcol _ (by omega))
      have h3 : In (m + (l + 1)) 0 := hcol _ (by omega)
      have := h_le _ _ (hconv m 0 l h2 h3).1
      omega
  have hsteep : ∀ m, m₀ ≤ m → m + 1 ≤ i₁ → h (m + 1) < h m := by
    intro m hm hm1
    by_contra! hge
    have h1 := hmax (m + 1) hm1
    obtain ⟨k, rfl⟩ : ∃ k, m = m₀ + k := ⟨m - m₀, by omega⟩
    have h2 : In m₀ (h (m₀ + k) + (k + 1)) :=
      hdown _ _ _ _ le_rfl (by omega) (h_spec _ (hcol _ hm₀))
    have h3 : In (m₀ + (k + 1)) (h (m₀ + k)) :=
      hdown _ _ _ _ le_rfl hge (h_spec _ (hcol _ (by omega)))
    have := h_le _ _ (hconv m₀ _ k h2 h3).2
    omega
  have hstrict : ∀ m m', m₀ ≤ m → m < m' → m' ≤ i₁ → h m' < h m := by
    intro m m' h1 h2 h3
    exact (hanti (m + 1) m' h2 h3).trans_lt (hsteep m h1 (by omega))
  -- the heights that occur
  let V := (Finset.range (i₁ + 1)).image h
  have hV : Finset.Icc (h m₀) (h 0) ∪ (Finset.Ioc m₀ i₁).image h ⊆ V := by
    intro v hv
    rcases Finset.mem_union.1 hv with hv | hv
    · obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hv
      let m := Nat.findGreatest (fun m => v ≤ h m) m₀
      have h3 : v ≤ h m := Nat.findGreatest_spec (P := fun m => v ≤ h m) (Nat.zero_le _) h2
      have h4 : m ≤ m₀ := Nat.findGreatest_le _
      refine Finset.mem_image.2 ⟨m, Finset.mem_range.2 (by omega), ?_⟩
      rcases h4.eq_or_lt with h5 | h5
      · rw [h5] at h3 ⊢; omega
      · have h6 := hflat m h5
        have h7 : ¬ v ≤ h (m + 1) :=
          Nat.findGreatest_is_greatest (P := fun m => v ≤ h m) (Nat.lt_succ_self m) h5
        omega
    · obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hv
      exact Finset.mem_image.2 ⟨m, Finset.mem_range.2 (by have := Finset.mem_Ioc.1 hm; omega), rfl⟩
  have hcardV : (h 0 + 1 - h m₀) + (i₁ - m₀) ≤ V.card := by
    refine le_trans ?_ (Finset.card_le_card hV)
    rw [Finset.card_union_of_disjoint, Nat.card_Icc, Finset.card_image_of_injOn, Nat.card_Ioc]
    · intro m hm m' hm' he
      simp only [Finset.coe_Ioc, Set.mem_Ioc] at hm hm'
      rcases lt_trichotomy m m' with h1 | h1 | h1
      · exact absurd he (hstrict m m' hm.1.le h1 hm'.2).ne'
      · exact h1
      · exact absurd he (hstrict m' m hm'.1.le h1 hm.2).ne
    · rw [Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hv'
      have h1 := Finset.mem_Ioc.1 hm
      have := hstrict m₀ m le_rfl h1.1 h1.2
      have := (Finset.mem_Icc.1 hv).1
      omega
  have hVT : V.card ≤ (stairs In B).card := by
    let g : ℕ → ℕ × ℕ := fun v => (Nat.findGreatest (fun m => m ≤ i₁ ∧ h m = v) i₁, v)
    refine Finset.card_le_card_of_injOn g ?_ fun v _ w _ he => congrArg Prod.snd he
    intro v hv
    obtain ⟨m, hm, hmv⟩ := Finset.mem_image.1 hv
    have hm' : m ≤ i₁ := Nat.lt_succ_iff.1 (Finset.mem_range.1 hm)
    set m₂ := Nat.findGreatest (fun m => m ≤ i₁ ∧ h m = v) i₁ with hm₂
    obtain ⟨h1, h2⟩ : m₂ ≤ i₁ ∧ h m₂ = v :=
      Nat.findGreatest_spec (P := fun m => m ≤ i₁ ∧ h m = v) hm' ⟨hm', hmv⟩
    refine (mem_stairs hB).2 ⟨?_, ?_, ?_⟩
    · exact (congrArg (In m₂) h2).mp (h_spec m₂ (hcol _ h1))
    · intro h3
      have h4 : m₂ + 1 ≤ i₁ := hi₁' _ (hdown _ _ _ _ le_rfl (Nat.zero_le _) h3)
      have h5 : h (m₂ + 1) = v := le_antisymm (h2 ▸ hanti _ _ (Nat.le_succ _) h4) (h_le _ _ h3)
      exact Nat.findGreatest_is_greatest (P := fun m => m ≤ i₁ ∧ h m = v)
        (Nat.lt_succ_self m₂) h4 ⟨h4, h5⟩
    · intro h3
      have h4 : v + 1 ≤ h m₂ := h_le _ _ h3
      omega
  have h1 := hM _ _ (h_spec _ (hcol _ hm₀))
  have h2 := h_le _ _ hj
  have h3 := hi₁' _ hi
  have h4 := hanti 0 m₀ (Nat.zero_le _) hm₀
  omega

end Staircase

/-! ### Folded points without common upper bounds -/

lemma card_le_ncard_corners {ρ a b : ℝ} {A : Finset (ℝ × ℝ)} (hA : ∀ p ∈ A, p ∈ quarterDisk ρ a b)
    (hjoin : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → ρ ^ 2 < (max p.1 q.1) ^ 2 + (max p.2 q.2) ^ 2) :
    A.card ≤ (corners ρ a b).ncard := by
  classical
  have h : ∀ p ∈ A, ∃ c ∈ corners ρ a b, p ≤ c := fun p hp => by
    obtain ⟨c, h1, h2⟩ := (finite_quarterDisk ρ a b).exists_le_maximal (hA p hp)
    exact ⟨c, h2, h1⟩
  choose! g hg hpg using h
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn g (fun p hp => hg p hp) ?_ (finite_corners ρ a b)
  intro p hp q hq he
  by_contra hne
  have h1 := hjoin p hp q hq hne
  have h2 := hpg p hp
  have h3 := hpg q hq
  rw [← he] at h3
  have h4 := (hg p hp).prop
  have h5 : max p.1 q.1 ≤ (g p).1 := max_le h2.1 h3.1
  have h6 : max p.2 q.2 ≤ (g p).2 := max_le h2.2 h3.2
  have h7 : 0 ≤ max p.1 q.1 := (folded_nonneg (hA p hp).1).trans (le_max_left _ _)
  have h8 : 0 ≤ max p.2 q.2 := (folded_nonneg (hA p hp).2.1).trans (le_max_left _ _)
  have h9 := h4.2.2
  nlinarith

/-! ### A unit sublattice at a centre of minimum rank -/

/-- The unit sublattice `(cx + ℕ) × (cy + ℕ)` of the folded points, with `R` columns and `R` rows
meeting the disk, at a centre whose rank is below `2R - √2 R + 1/2`. -/
structure Grid (R : ℕ) (a b cx cy : ℝ) : Prop where
  hR : 1 ≤ R
  cx0 : 0 ≤ cx
  cy0 : 0 ≤ cy
  hx : ∀ m : ℕ, cx + m ∈ folded a
  hy : ∀ n : ℕ, cy + n ∈ folded b
  sum : 1 / 2 ≤ cx + cy
  topx : (cx + (R - 1)) ^ 2 + cy ^ 2 ≤ (R : ℝ) ^ 2
  topy : cx ^ 2 + (cy + (R - 1)) ^ 2 ≤ (R : ℝ) ^ 2
  hmin : ((corners (R : ℝ) a b).ncard : ℝ) < 2 * R - Real.sqrt 2 * R + 1 / 2

namespace Grid

variable {R : ℕ} {a b cx cy : ℝ}

/-- Membership of a sublattice point in the disk. -/
def In (R : ℕ) (cx cy : ℝ) (m n : ℕ) : Prop := (cx + m) ^ 2 + (cy + n) ^ 2 ≤ (R : ℝ) ^ 2

/-- The real point of a sublattice index. -/
def pt (cx cy : ℝ) (p : ℕ × ℕ) : ℝ × ℝ := (cx + p.1, cy + p.2)

lemma pt_injective : Function.Injective (pt cx cy) := by
  rintro ⟨m, n⟩ ⟨m', n'⟩ h
  simp only [pt, Prod.mk.injEq, add_right_inj, Nat.cast_inj] at h
  exact Prod.ext h.1 h.2

variable (G : Grid R a b cx cy)
include G

lemma swap : Grid R b a cy cx where
  hR := G.hR
  cx0 := G.cy0
  cy0 := G.cx0
  hx := G.hy
  hy := G.hx
  sum := by linarith [G.sum]
  topx := by linarith [G.topy]
  topy := by linarith [G.topx]
  hmin := by rw [ncard_corners_swap]; exact G.hmin

lemma down (m n m' n' : ℕ) (hm : m' ≤ m) (hn : n' ≤ n) (h : In R cx cy m n) : In R cx cy m' n' := by
  have h1 : (m' : ℝ) ≤ m := by exact_mod_cast hm
  have h2 : (n' : ℝ) ≤ n := by exact_mod_cast hn
  have h3 := G.cx0
  have h4 := G.cy0
  have h5 : (0 : ℝ) ≤ m' := Nat.cast_nonneg _
  have h6 : (0 : ℝ) ≤ n' := Nat.cast_nonneg _
  have h : (cx + m) ^ 2 + (cy + n) ^ 2 ≤ (R : ℝ) ^ 2 := h
  show (cx + m') ^ 2 + (cy + n') ^ 2 ≤ (R : ℝ) ^ 2
  nlinarith

lemma bound (m n : ℕ) (h : In R cx cy m n) : m ≤ R ∧ n ≤ R := by
  have h : (cx + m) ^ 2 + (cy + n) ^ 2 ≤ (R : ℝ) ^ 2 := h
  have h3 := G.cx0
  have h4 := G.cy0
  have h1 : cx + m ≤ R := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (cy + n)]) (Nat.cast_nonneg R) |>.2
  have h2 : cy + n ≤ R := abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg (cx + m)]) (Nat.cast_nonneg R) |>.2
  exact ⟨by exact_mod_cast (by linarith : (m : ℝ) ≤ R), by exact_mod_cast (by linarith : (n : ℝ) ≤ R)⟩

omit G in
/-- The disk is convex along anti-diagonals. -/
lemma conv_real {ρ x y s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (h0 : x ^ 2 + y ^ 2 ≤ ρ) (h1 : (x + t) ^ 2 + (y - t) ^ 2 ≤ ρ) :
    (x + s) ^ 2 + (y - s) ^ 2 ≤ ρ := by
  rcases (hs.trans hst).eq_or_lt with h | h
  · have : s = 0 := by linarith
    subst this; simpa using h0
  · have h2 : t * ((x + s) ^ 2 + (y - s) ^ 2) ≤ t * ρ := by
      have : t * ((x + s) ^ 2 + (y - s) ^ 2) = (t - s) * (x ^ 2 + y ^ 2) +
        s * ((x + t) ^ 2 + (y - t) ^ 2) - 2 * (s * (t - s) * t) := by ring
      rw [this]
      nlinarith [mul_nonneg (mul_nonneg hs (sub_nonneg.2 hst)) h.le,
        mul_le_mul_of_nonneg_left h0 (sub_nonneg.2 hst), mul_le_mul_of_nonneg_left h1 hs]
    exact le_of_mul_le_mul_left h2 h

lemma conv (m n k : ℕ) (h0 : In R cx cy m (n + (k + 1))) (h1 : In R cx cy (m + (k + 1)) n) :
    In R cx cy (m + 1) (n + k) ∧ In R cx cy (m + k) (n + 1) := by
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have h0' : (cx + m) ^ 2 + (cy + n + (k + 1)) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have : (cx + m) ^ 2 + (cy + (n + (k + 1) : ℕ)) ^ 2 ≤ (R : ℝ) ^ 2 := h0
    push_cast at this; linarith
  have h1' : (cx + m + (k + 1)) ^ 2 + (cy + n + (k + 1) - (k + 1)) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have : (cx + (m + (k + 1) : ℕ)) ^ 2 + (cy + n) ^ 2 ≤ (R : ℝ) ^ 2 := h1
    push_cast at this; linarith
  constructor
  · have := conv_real (s := 1) zero_le_one (by linarith) h0' h1'
    show (cx + (m + 1 : ℕ)) ^ 2 + (cy + (n + k : ℕ)) ^ 2 ≤ (R : ℝ) ^ 2
    push_cast; linarith
  · have := conv_real (s := (k : ℝ)) hk (by linarith) h0' h1'
    show (cx + (m + k : ℕ)) ^ 2 + (cy + (n + 1 : ℕ)) ^ 2 ≤ (R : ℝ) ^ 2
    push_cast; linarith

open Classical in
/-- The maximal points of the sublattice. -/
noncomputable def top (_ : Grid R a b cx cy) : Finset (ℕ × ℕ) := stairs (In R cx cy) R

lemma mem_top {m n : ℕ} : (m, n) ∈ G.top ↔
    In R cx cy m n ∧ ¬ In R cx cy (m + 1) n ∧ ¬ In R cx cy m (n + 1) := by
  classical exact mem_stairs G.bound

/-- If the sums of sublattice points in the disk are at most `S`, there are at least
`2R - 1 + cx + cy - S` maximal ones. -/
lemma le_card_top {M : ℕ} (hM : ∀ m n, In R cx cy m n → m + n ≤ M) :
    2 * (R : ℝ) - 1 ≤ G.top.card + M := by
  classical
  have hR := G.hR
  have h := staircase_card (In := In R cx cy) (B := R) G.down G.bound G.conv
    (i₀ := R - 1) (j₀ := R - 1) (M := M)
    (by have := G.topx; show (cx + ((R - 1 : ℕ) : ℝ)) ^ 2 + (cy + ((0 : ℕ) : ℝ)) ^ 2 ≤ _
        push_cast [Nat.cast_sub hR]; linarith)
    (by have := G.topy; show (cx + ((0 : ℕ) : ℝ)) ^ 2 + (cy + ((R - 1 : ℕ) : ℝ)) ^ 2 ≤ _
        push_cast [Nat.cast_sub hR]; linarith) hM
  have h' : 2 * R ≤ (stairs (In R cx cy) R).card + M + 1 := by omega
  have h'' : 2 * (R : ℝ) ≤ (stairs (In R cx cy) R).card + M + 1 := by exact_mod_cast h'
  show _ ≤ ((stairs (In R cx cy) R).card : ℝ) + M
  linarith

omit G in
lemma add_le_sqrt_two {x y : ℝ} (h : x ^ 2 + y ^ 2 ≤ (R : ℝ) ^ 2) : x + y ≤ Real.sqrt 2 * R := by
  have h2 : (0 : ℝ) ≤ Real.sqrt 2 * R := by positivity
  refine abs_le_of_sq_le_sq' ?_ h2 |>.2
  rw [mul_pow, Real.sq_sqrt (by norm_num)]
  nlinarith [sq_nonneg (x - y)]

/-- The unconditional count. -/
lemma card_top_ge : 2 * (R : ℝ) - 1 + cx + cy - Real.sqrt 2 * R ≤ G.top.card := by
  classical
  have hR := G.hR
  have h00 : In R cx cy 0 0 := G.down (R - 1) 0 0 0 (Nat.zero_le _) le_rfl (by
    have := G.topx; show (cx + ((R - 1 : ℕ) : ℝ)) ^ 2 + (cy + ((0 : ℕ) : ℝ)) ^ 2 ≤ _
    push_cast [Nat.cast_sub hR]; linarith)
  obtain ⟨⟨m, n⟩, hmn, hmax⟩ := Finset.exists_max_image
    ((Finset.range (R + 1) ×ˢ Finset.range (R + 1)).filter fun p => In R cx cy p.1 p.2)
    (fun p => p.1 + p.2) ⟨(0, 0), by simp [h00]⟩
  have h1 : In R cx cy m n := (Finset.mem_filter.1 hmn).2
  have h2 := G.le_card_top (M := m + n) fun m' n' h' => by
    have := G.bound _ _ h'
    exact hmax (m', n') (by simp [h', Nat.lt_succ_iff, this])
  have h3 := add_le_sqrt_two (x := cx + m) (y := cy + n) h1
  push_cast at h2
  linarith

lemma pt_mem {p : ℕ × ℕ} (hp : p ∈ G.top) : pt cx cy p ∈ quarterDisk (R : ℝ) a b :=
  ⟨G.hx _, G.hy _, (G.mem_top.1 hp).1⟩

/-- Two distinct maximal sublattice points have no common upper bound in the disk. -/
lemma top_join {p q : ℕ × ℕ} (hp : p ∈ G.top) (hq : q ∈ G.top) (hne : p ≠ q) :
    (R : ℝ) ^ 2 < (max (pt cx cy p).1 (pt cx cy q).1) ^ 2 + (max (pt cx cy p).2 (pt cx cy q).2) ^ 2 := by
  obtain ⟨m, n⟩ := p
  obtain ⟨m', n'⟩ := q
  obtain ⟨h1, h2, h3⟩ := G.mem_top.1 hp
  obtain ⟨h1', h2', h3'⟩ := G.mem_top.1 hq
  have e1 : max (cx + (m : ℝ)) (cx + m') = cx + ((max m m' : ℕ) : ℝ) := by
    rw [max_add_add_left, Nat.cast_max]
  have e2 : max (cy + (n : ℝ)) (cy + n') = cy + ((max n n' : ℕ) : ℝ) := by
    rw [max_add_add_left, Nat.cast_max]
  simp only [pt, e1, e2]
  by_contra hle
  have hin : In R cx cy (max m m') (max n n') := not_lt.1 hle
  have hm : m = m' := by
    rcases lt_trichotomy m m' with h | h | h
    · exact absurd (G.down _ _ (m + 1) n (by omega) (by omega) hin) h2
    · exact h
    · exact absurd (G.down _ _ (m' + 1) n' (by omega) (by omega) hin) h2'
  subst hm
  have hn : n = n' := by
    rcases lt_trichotomy n n' with h | h | h
    · exact absurd (G.down _ _ m (n + 1) (by omega) (by omega) hin) h3
    · exact h
    · exact absurd (G.down _ _ m (n' + 1) (by omega) (by omega) hin) h3'
  subst hn
  exact hne rfl

/-- One folded point that has no upper bound in common with any maximal sublattice point raises the
rank above the minimum. -/
lemma false_of_extra {P : ℝ × ℝ} (hP : P ∈ quarterDisk (R : ℝ) a b)
    (h : ∀ m n, (m, n) ∈ G.top → (R : ℝ) ^ 2 < (max P.1 (cx + m)) ^ 2 + (max P.2 (cy + n)) ^ 2) :
    False := by
  classical
  have h1 : P ∉ G.top.image (pt cx cy) := by
    intro hP'
    obtain ⟨⟨m, n⟩, hq, rfl⟩ := Finset.mem_image.1 hP'
    have := h m n hq
    simp only [pt, max_self] at this
    exact absurd (G.pt_mem hq).2.2 (not_le.2 this)
  have h2 := card_le_ncard_corners (ρ := (R : ℝ)) (a := a) (b := b)
    (A := insert P (G.top.image (pt cx cy))) ?_ ?_
  · rw [Finset.card_insert_of_notMem h1, Finset.card_image_of_injective _ pt_injective] at h2
    have h3 : ((G.top.card : ℝ) + 1) ≤ (corners (R : ℝ) a b).ncard := by exact_mod_cast h2
    linarith [G.hmin, G.card_top_ge, G.sum]
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hP
    · obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact G.pt_mem hq
  · intro p hp q hq hne
    rcases Finset.mem_insert.1 hp with hpP | hp1 <;> rcases Finset.mem_insert.1 hq with hqP | hq1
    · exact absurd (hpP.trans hqP.symm) hne
    · obtain ⟨⟨m, n⟩, hq2, hq3⟩ := Finset.mem_image.1 hq1
      rw [hpP, ← hq3]
      exact h m n hq2
    · obtain ⟨⟨m, n⟩, hp2, hp3⟩ := Finset.mem_image.1 hp1
      rw [hqP, ← hp3, max_comm, max_comm (pt cx cy (m, n)).2]
      exact h m n hp2
    · obtain ⟨p', hp2, hp3⟩ := Finset.mem_image.1 hp1
      obtain ⟨q', hq2, hq3⟩ := Finset.mem_image.1 hq1
      rw [← hp3, ← hq3]
      exact G.top_join hp2 hq2 fun h => hne (by rw [← hp3, ← hq3, h])

/-- Replacing one maximal sublattice point by two folded points raises the rank above the
minimum. -/
lemma false_of_replace {P Q : ℝ × ℝ} {q₀ : ℕ × ℕ} (hq₀ : q₀ ∈ G.top)
    (hP : P ∈ quarterDisk (R : ℝ) a b) (hQ : Q ∈ quarterDisk (R : ℝ) a b)
    (hPQ : (R : ℝ) ^ 2 < (max P.1 Q.1) ^ 2 + (max P.2 Q.2) ^ 2)
    (h : ∀ m n, (m, n) ∈ G.top → (m, n) ≠ q₀ →
      (R : ℝ) ^ 2 < (max P.1 (cx + m)) ^ 2 + (max P.2 (cy + n)) ^ 2 ∧
      (R : ℝ) ^ 2 < (max Q.1 (cx + m)) ^ 2 + (max Q.2 (cy + n)) ^ 2) : False := by
  classical
  set A := (G.top.erase q₀).image (pt cx cy) with hA
  have hne : ∀ S : ℝ × ℝ, S ∈ quarterDisk (R : ℝ) a b → (∀ m n, (m, n) ∈ G.top → (m, n) ≠ q₀ →
      (R : ℝ) ^ 2 < (max S.1 (cx + m)) ^ 2 + (max S.2 (cy + n)) ^ 2) → S ∉ A := by
    intro S hS h1 hS'
    obtain ⟨⟨m, n⟩, hq, rfl⟩ := Finset.mem_image.1 hS'
    obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hq
    have := h1 m n h3 h2
    simp only [pt, max_self] at this
    exact absurd hS.2.2 (not_le.2 this)
  have hPA := hne P hP fun m n h1 h2 => (h m n h1 h2).1
  have hQA := hne Q hQ fun m n h1 h2 => (h m n h1 h2).2
  have hPQ' : P ≠ Q := by
    rintro rfl
    simp only [max_self] at hPQ
    exact absurd hP.2.2 (not_le.2 hPQ)
  have hPA' : P ∉ insert Q A := by simp [hPQ', hPA]
  have h2 := card_le_ncard_corners (ρ := (R : ℝ)) (a := a) (b := b) (A := insert P (insert Q A)) ?_ ?_
  · rw [Finset.card_insert_of_notMem hPA', Finset.card_insert_of_notMem hQA,
      Finset.card_image_of_injective _ pt_injective, Finset.card_erase_add_one hq₀] at h2
    have h3 : ((G.top.card : ℝ) + 1) ≤ (corners (R : ℝ) a b).ncard := by exact_mod_cast h2
    linarith [G.hmin, G.card_top_ge, G.sum]
  · intro p hp
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hP
    rcases Finset.mem_insert.1 hp with rfl | hp
    · exact hQ
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
    exact G.pt_mem (Finset.mem_erase.1 hq).2
  · have hsymm : ∀ p q : ℝ × ℝ, (R : ℝ) ^ 2 < (max p.1 q.1) ^ 2 + (max p.2 q.2) ^ 2 →
        (R : ℝ) ^ 2 < (max q.1 p.1) ^ 2 + (max q.2 p.2) ^ 2 := fun p q h => by
      rwa [max_comm q.1, max_comm q.2]
    have hPA2 : ∀ p ∈ A, (R : ℝ) ^ 2 < (max P.1 p.1) ^ 2 + (max P.2 p.2) ^ 2 ∧
        (R : ℝ) ^ 2 < (max Q.1 p.1) ^ 2 + (max Q.2 p.2) ^ 2 := by
      intro p hp
      obtain ⟨⟨m, n⟩, hq, rfl⟩ := Finset.mem_image.1 hp
      obtain ⟨h2, h3⟩ := Finset.mem_erase.1 hq
      exact h m n h3 h2
    intro p hp q hq hne
    rcases Finset.mem_insert.1 hp with hpP | hp1
    · rcases Finset.mem_insert.1 hq with hqP | hq1
      · exact absurd (hpP.trans hqP.symm) hne
      rw [hpP]
      rcases Finset.mem_insert.1 hq1 with hqQ | hq2
      · rw [hqQ]; exact hPQ
      · exact (hPA2 q hq2).1
    rcases Finset.mem_insert.1 hq with hqP | hq1
    · rw [hqP]
      rcases Finset.mem_insert.1 hp1 with hpQ | hp2
      · rw [hpQ]; exact hsymm _ _ hPQ
      · exact hsymm _ _ (hPA2 p hp2).1
    rcases Finset.mem_insert.1 hp1 with hpQ | hp2
    · rcases Finset.mem_insert.1 hq1 with hqQ | hq2
      · exact absurd (hpQ.trans hqQ.symm) hne
      · rw [hpQ]; exact (hPA2 q hq2).2
    rcases Finset.mem_insert.1 hq1 with hqQ | hq2
    · rw [hqQ]; exact hsymm _ _ (hPA2 p hp2).2
    obtain ⟨p', hp3, hp4⟩ := Finset.mem_image.1 hp2
    obtain ⟨q', hq3, hq4⟩ := Finset.mem_image.1 hq2
    rw [← hp4, ← hq4]
    exact G.top_join (Finset.mem_erase.1 hp3).2 (Finset.mem_erase.1 hq3).2 fun h =>
      hne (by rw [← hp4, ← hq4, h])

/-- If the largest coordinate sum in the sublattice is at most `√2 R - g`, the rank is above the
minimum as soon as `3/2 ≤ g + cx + cy`. -/
lemma false_of_sum_le {m n : ℕ} {g : ℝ} (hM : ∀ m' n', In R cx cy m' n' → m' + n' ≤ m + n)
    (hS : (cx + m) + (cy + n) ≤ Real.sqrt 2 * R - g) (hg : 3 / 2 ≤ g + cx + cy) : False := by
  classical
  have h1 := G.le_card_top hM
  have h2 := card_le_ncard_corners (ρ := (R : ℝ)) (a := a) (b := b) (A := G.top.image (pt cx cy))
    (by
      intro p hp
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hp
      exact G.pt_mem hq)
    (by
      intro p hp q hq hne
      obtain ⟨p', hp2, hp3⟩ := Finset.mem_image.1 hp
      obtain ⟨q', hq2, hq3⟩ := Finset.mem_image.1 hq
      rw [← hp3, ← hq3]
      exact G.top_join hp2 hq2 fun h => hne (by rw [← hp3, ← hq3, h]))
  rw [Finset.card_image_of_injective _ pt_injective] at h2
  have h3 : (G.top.card : ℝ) ≤ (corners (R : ℝ) a b).ncard := by exact_mod_cast h2
  push_cast at h1
  linarith [G.hmin]

end Grid

end MinCells

end LatticeDisk
