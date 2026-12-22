import LatticeDisk.Ferrers.Surplus

/-!
# Covers of a Ferrers shape with at most one rectangle

If no large drop of the row lengths is followed by a slow one (`NoFastSlow`), an optimal partition
uses at most one rectangle, and `κ_d` is bounded below by the line-only and one-rectangle costs.
Row indices start at `0`, so `F.rowLen p` is the paper's `λ_{p+1}`.
-/

namespace LatticeDisk.Radial

open Finset Ferrers

variable {F : YoungDiagram} {d : ℕ}

/-- The exclusion that Step 1 of `thm:disk-reduction` derives from concavity of the circle. -/
def NoFastSlow (F : YoungDiagram) : Prop :=
  ∀ s₁ s₂ s₃, s₁ < s₂ → s₂ < s₃ → s₃ < F.colLen 0 →
    F.rowLen s₂ + (s₂ - s₁) + 2 ≤ F.rowLen s₁ → F.rowLen s₂ + 2 ≤ F.rowLen s₃ + (s₃ - s₂) → False

/-- A rectangle price above every line-only cost. -/
def big (F : YoungDiagram) : ℕ := F.colLen 0 + F.rowLen 0 + 1

/-- The line-only cost of the sub-shape of rows from `p` on and the first `q` columns. -/
def lineCost (F : YoungDiagram) (p q : ℕ) : ℕ := Cd (big F) F p q

lemma rowLen_colLen_lt {q : ℕ} (hq : 0 < q) : F.rowLen (F.colLen (q - 1)) < q := by
  by_contra h
  exact lt_irrefl _ (lt_colLen.2 (show q - 1 < F.rowLen (F.colLen (q - 1)) by omega))

lemma le_rowLen_of_lt {q s : ℕ} (hq : 0 < q) (hs : s < F.colLen (q - 1)) : q ≤ F.rowLen s := by
  have := lt_colLen.1 hs
  omega

lemma lineCost_le_rows (p r q : ℕ) : lineCost F p q ≤ r + lineCost F (p + r) q := by
  induction r with
  | zero => simp
  | succ r ih =>
    have := C_row (d := big F) (F := F) (p + r) q
    unfold lineCost at *
    rw [← add_assoc p r 1]
    omega

/-- Step 1 of `thm:disk-reduction`, as an inequality for the dynamic program. -/
theorem cd_ge (hF : NoFastSlow F) (hd : 2 ≤ d) (n : ℕ) : ∀ p q, F.colLen 0 - p + q ≤ n →
    lineCost F p q ≤ Cd d F p q ∨
      ∃ i t, p ≤ i ∧ 0 < t ∧ t ≤ q ∧ t ≤ F.rowLen i ∧
        (i - p) + (min q (F.rowLen i) - t) + d + lineCost F (F.colLen (t - 1)) t ≤
          Cd d F p q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hn
  by_cases h0 : F.colLen 0 ≤ p ∨ q = 0
  · left; unfold lineCost; rw [Cd, dif_pos h0]; exact Nat.zero_le _
  push Not at h0
  have hq : 0 < q := by omega
  rcases Nat.lt_or_ge (F.rowLen p) q with hl | hl
  · have h1 := ih (F.colLen 0 - p + F.rowLen p) (by omega) p _ le_rfl
    rw [C_shrink hl.le]
    rcases h1 with h1 | ⟨i, t, h1, h2, h3, h4, h5⟩
    · left; unfold lineCost at *; rwa [C_shrink hl.le]
    · have := F.rowLen_anti p i h1
      exact Or.inr ⟨i, t, h1, h2, by omega, h4, by
        rw [min_eq_right this] at h5; rwa [min_eq_right (by omega)]⟩
  have hp' : p < F.colLen (q - 1) := lt_colLen.2 (by omega)
  have key : (∀ x, (x = 1 + Cd d F (p + 1) q ∨ x = 1 + Cd d F p (q - 1) ∨
      x = d + Cd d F (F.colLen (q - 1)) q) → lineCost F p q ≤ x ∨
      ∃ i t, p ≤ i ∧ 0 < t ∧ t ≤ q ∧ t ≤ F.rowLen i ∧
        (i - p) + (min q (F.rowLen i) - t) + d + lineCost F (F.colLen (t - 1)) t ≤ x) := by
    rintro x (rfl | rfl | rfl)
    · rcases ih (F.colLen 0 - (p + 1) + q) (by omega) (p + 1) q le_rfl with
        h1 | ⟨i, t, h1, h2, h3, h4, h5⟩
      · left
        have := C_row (d := big F) (F := F) p q
        unfold lineCost at *; omega
      · exact Or.inr ⟨i, t, by omega, h2, h3, h4, by omega⟩
    · rcases ih (F.colLen 0 - p + (q - 1)) (by omega) p (q - 1) le_rfl with
        h1 | ⟨i, t, h1, h2, h3, h4, h5⟩
      · left
        have := C_col (d := big F) (F := F) p q
        unfold lineCost at *; omega
      · exact Or.inr ⟨i, t, h1, h2, by omega, h4, by omega⟩
    · rcases ih (F.colLen 0 - F.colLen (q - 1) + q) (by omega) (F.colLen (q - 1)) q le_rfl with
        h1 | ⟨i, t, h1, h2, h3, h4, h5⟩
      · exact Or.inr ⟨p, q, le_rfl, hq, le_rfl, hl, by rw [min_eq_left hl]; omega⟩
      · right
        set p₁ := F.colLen (q - 1) with hp₁
        set p₃ := F.colLen (t - 1) with hp₃
        have hlt : F.rowLen p₁ < q := rowLen_colLen_lt hq
        have hi1 := F.rowLen_anti p₁ i h1
        have hi3 : i < p₃ := lt_colLen.2 (by omega)
        have hp₃N : p₃ ≤ F.colLen 0 := F.colLen_anti _ _ (Nat.zero_le _)
        have hlt3 : F.rowLen p₃ < t := rowLen_colLen_lt h2
        rw [min_eq_right (by omega)] at h5
        have e1 : lineCost F (F.colLen (t - 1)) t = lineCost F p₃ t := rfl
        have e2 : lineCost F (F.colLen (q - 1)) q = lineCost F p₁ q := rfl
        by_cases hA : q - t ≤ d + (i - p₁) + (F.rowLen i - t)
        · exact ⟨p, t, le_rfl, h2, h3, by omega, by rw [min_eq_left hl]; omega⟩
        by_cases hB : p₃ - i ≤ (F.rowLen i - t) + d
        · refine ⟨p, q, le_rfl, hq, le_rfl, hl, ?_⟩
          have h6 := lineCost_le_rows (F := F) p₁ (p₃ - p₁) q
          rw [Nat.add_sub_cancel' (by omega)] at h6
          have h7 : lineCost F p₃ q = lineCost F p₃ t := by
            unfold lineCost
            rw [C_shrink (show F.rowLen p₃ ≤ q by omega), C_shrink hlt3.le]
          rw [min_eq_left hl]
          omega
        · exfalso
          have h8 : q ≤ F.rowLen (p₁ - 1) := le_rowLen_of_lt hq (by omega)
          have h9 : t ≤ F.rowLen (p₃ - 1) := le_rowLen_of_lt h2 (by omega)
          exact hF (p₁ - 1) i (p₃ - 1) (by omega) (by omega) (by omega) (by omega) (by omega)
  rw [C_step hq hl]
  rcases min_choice (1 + Cd d F (p + 1) q)
    (min (1 + Cd d F p (q - 1)) (d + Cd d F (F.colLen (q - 1)) q)) with hm | hm
  · rw [hm]; exact key _ (Or.inl rfl)
  · rw [hm]
    rcases min_choice (1 + Cd d F p (q - 1)) (d + Cd d F (F.colLen (q - 1)) q) with hm' | hm'
    · rw [hm']; exact key _ (Or.inr (Or.inl rfl))
    · rw [hm']; exact key _ (Or.inr (Or.inr rfl))

/-! ### Lower bounds for the two kinds of cover -/

/-- A line-only cover of a sub-shape deletes the first `j` columns and every row meeting the next. -/
theorem lineCost_ge (n : ℕ) : ∀ p q, F.colLen 0 - p + q ≤ n → q ≤ F.rowLen 0 →
    q ≤ lineCost F p q ∨ ∃ j < q, (F.colLen j - p) + j ≤ lineCost F p q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hn hqM
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · exact Or.inl (Nat.zero_le _)
  by_cases h0 : F.colLen 0 ≤ p
  · exact Or.inr ⟨0, hq, by omega⟩
  rcases Nat.lt_or_ge (F.rowLen p) q with hl | hl
  · have h1 := ih (F.colLen 0 - p + F.rowLen p) (by omega) p _ le_rfl (by omega)
    have h2 : lineCost F p q = lineCost F p (F.rowLen p) := C_shrink hl.le
    rw [h2]
    rcases h1 with h1 | ⟨j, h1, h3⟩
    · refine Or.inr ⟨_, hl, ?_⟩
      have h4 : F.colLen (F.rowLen p) ≤ p := by
        by_contra hc
        exact lt_irrefl _ (lt_colLen.1 (not_le.1 hc))
      omega
    · exact Or.inr ⟨j, by omega, h3⟩
  · have hp' : p < F.colLen (q - 1) := lt_colLen.2 (by omega)
    have h1 := ih (F.colLen 0 - (p + 1) + q) (by omega) (p + 1) q le_rfl hqM
    have h2 := ih (F.colLen 0 - p + (q - 1)) (by omega) p (q - 1) le_rfl (by omega)
    have h3 : lineCost F p q = _ := C_step hq hl
    rcases min_choice (1 + Cd (big F) F (p + 1) q)
      (min (1 + Cd (big F) F p (q - 1)) (big F + Cd (big F) F (F.colLen (q - 1)) q)) with hm | hm
    · rw [h3, hm]
      unfold lineCost at h1
      rcases h1 with h1 | ⟨j, h1, h4⟩
      · left; omega
      · exact Or.inr ⟨j, h1, by omega⟩
    · rw [h3, hm]
      rcases min_choice (1 + Cd (big F) F p (q - 1))
        (big F + Cd (big F) F (F.colLen (q - 1)) q) with hm' | hm'
      · rw [hm']
        unfold lineCost at h2
        rcases h2 with h2 | ⟨j, h2, h4⟩
        · left; omega
        · exact Or.inr ⟨j, by omega, by omega⟩
      · rw [hm']
        left; unfold big; omega

/-- An anti-diagonal matching bounds every line-only cover. -/
theorem le_lineCost_of_antidiag {L : ℕ} (hL : L ≤ F.colLen 0) (h : ∀ t < L, (t, L - 1 - t) ∈ F) :
    L ≤ lineCost F 0 (F.rowLen 0) := by
  have hp : IsPacking (big F) F L (fun t => (t : ℕ)) (fun t => L - 1 - (t : ℕ)) := by
    refine ⟨fun s t hst => hst, fun s t hst => ?_, fun t => h t t.2, fun s t hst => ?_⟩
    · have h1 : (s : ℕ) < t := hst
      have := t.2
      change L - 1 - (t : ℕ) < L - 1 - (s : ℕ)
      omega
    · have := t.2
      unfold big at hst
      omega
  exact hp.le_C

/-- The lower bound of Steps 2 and 3 of `thm:disk-reduction`, with slack `2 e`. -/
theorem kappa_lower (hF : NoFastSlow F) (hd : 2 ≤ d) (e : ℕ)
    (hline : min (F.colLen 0) (F.rowLen 0) ≤ lineCost F 0 (F.rowLen 0) + 2 * e)
    (hrow : ∀ i p, i < p → p < F.colLen 0 → F.rowLen i + 2 ≤ F.rowLen p + (p - i) →
      F.rowLen 0 ≤ F.rowLen i + i + e)
    (hcol : ∀ i p, i < p → p < F.rowLen 0 → F.colLen i + 2 ≤ F.colLen p + (p - i) →
      F.colLen 0 ≤ F.colLen i + i + e) :
    min (F.colLen 0) (min (F.rowLen 0) (B F + d - 1)) ≤ kappa d F + 2 * e := by
  rw [kappa_eq_C]
  by_cases hlt : lineCost F 0 (F.rowLen 0) ≤ Cd d F 0 (F.rowLen 0)
  · omega
  obtain ⟨i, t, -, h2, h3, h4, h5⟩ := (cd_ge hF hd _ 0 (F.rowLen 0) le_rfl).resolve_left hlt
  obtain ⟨p, hp⟩ : ∃ p, p = F.colLen (t - 1) := ⟨_, rfl⟩
  rw [← hp] at h5
  have hiM := F.rowLen_anti 0 i (Nat.zero_le _)
  rw [min_eq_right hiM] at h5
  have hip : i < p := hp ▸ lt_colLen.2 (by omega)
  have hpN : p ≤ F.colLen 0 := hp ▸ F.colLen_anti _ _ (Nat.zero_le _)
  have hpt : F.rowLen p < t := hp ▸ rowLen_colLen_lt h2
  have hpt' : t ≤ F.rowLen (p - 1) := le_rowLen_of_lt h2 (by omega)
  have hshr : lineCost F p t = lineCost F p (F.rowLen p) := C_shrink hpt.le
  have h6 := lineCost_le_rows (F := F) 0 p (F.rowLen 0)
  rw [zero_add] at h6
  have h7 : lineCost F p (F.rowLen 0) = lineCost F p (F.rowLen p) :=
    C_shrink (F.rowLen_anti 0 p (Nat.zero_le _))
  have h8 := hrow i (p - 1) (by omega) (by omega) (by omega)
  obtain ⟨j, hj, hj'⟩ : ∃ j ≤ F.rowLen p, F.colLen j - p + j ≤ lineCost F p (F.rowLen p) := by
    rcases lineCost_ge _ p (F.rowLen p) le_rfl (F.rowLen_anti 0 p (Nat.zero_le _)) with h | ⟨j, h, h'⟩
    · refine ⟨_, le_rfl, ?_⟩
      have : F.colLen (F.rowLen p) ≤ p := by
        by_contra hc
        exact lt_irrefl _ (lt_colLen.1 (not_le.1 hc))
      omega
    · exact ⟨j, h.le, h'⟩
  have h9 := lineCost_le_rows (F := F) 0 i (F.rowLen 0)
  rw [zero_add] at h9
  have h10 : lineCost F i (F.rowLen 0) = lineCost F i (F.rowLen i) := C_shrink hiM
  have h11 : lineCost F i (F.rowLen i) ≤ F.rowLen i := by
    simpa [lineCost] using C_le_cols (d := big F) (F := F) i 0 (F.rowLen i)
  have h12 := hcol j (t - 1) (by omega) (by omega) (by omega)
  have h13 := le_Pmax (F := F) (p := p) (by omega) hpN
  have h14 := Pmax_add_B F
  unfold lam at h13
  omega

/-! ### A partition realising the optimum -/

/-- The sub-shape has a partition of cost at most `c` with at most `r` rectangles. -/
def HasPart (d : ℕ) (F : YoungDiagram) (p q c r : ℕ) : Prop :=
  ∃ Rs Ls Cs, IsPartition (region F p q) Rs Ls Cs ∧ Rs.length ≤ r ∧ cost d Rs Ls Cs ≤ c

lemma HasPart.row {p q c r : ℕ} (h : HasPart d F (p + 1) q c r) : HasPart d F p q (c + 1) r := by
  obtain ⟨Rs, Ls, Cs, h1, h2, h3⟩ := h
  refine ⟨Rs, (region F p q).filter (fun c => c.1 = p) :: Ls, Cs,
    h1.add_row ?_ ?_ ⟨p, fun c hc => (mem_filter.1 hc).2⟩, h2, ?_⟩
  · ext c; simp only [mem_union, mem_filter, mem_region]; omega
  · rw [disjoint_left]; intro c hc hc'; simp only [mem_filter, mem_region] at hc hc'; omega
  · simp only [cost, List.length_cons] at *; omega

lemma HasPart.col {p q c r : ℕ} (h : HasPart d F p q c r) : HasPart d F p (q + 1) (c + 1) r := by
  obtain ⟨Rs, Ls, Cs, h1, h2, h3⟩ := h
  refine ⟨Rs, Ls, (region F p (q + 1)).filter (fun c => c.2 = q) :: Cs,
    h1.add_col ?_ ?_ ⟨q, fun c hc => (mem_filter.1 hc).2⟩, h2, ?_⟩
  · ext c; simp only [mem_union, mem_filter, mem_region]; omega
  · rw [disjoint_left]; intro c hc hc'; simp only [mem_filter, mem_region] at hc hc'; omega
  · simp only [cost, List.length_cons] at *; omega

lemma HasPart.rect {p q c r : ℕ} (hq : 0 < q) (h1 : p ≤ F.colLen (q - 1))
    (h : HasPart d F (F.colLen (q - 1)) q c r) : HasPart d F p q (c + d) (r + 1) := by
  obtain ⟨Rs, Ls, Cs, h1, h2, h3⟩ := h
  refine ⟨(Ico p (F.colLen (q - 1)) ×ˢ range q) :: Rs, Ls, Cs,
    h1.add_rect ?_ ?_ ⟨_, _, rfl⟩, by simpa using h2, ?_⟩
  · ext c
    have := lt_colLen (F := F) (p := c.1) (j := q - 1)
    simp only [mem_union, mem_product, mem_Ico, mem_range, mem_region]
    omega
  · rw [disjoint_left]; intro c hc hc'
    simp only [mem_product, mem_Ico, mem_range, mem_region] at hc hc'; omega
  · simp only [cost, List.length_cons, mul_add, mul_one] at *; omega

lemma HasPart.shrink {p q q' c r : ℕ} (hq : F.rowLen p ≤ q) (hq' : F.rowLen p ≤ q')
    (h : HasPart d F p q c r) : HasPart d F p q' c r := by
  have h1 : region F p q' = region F p q := by
    ext c
    rw [mem_region, mem_region]
    have := F.rowLen_anti p c.1
    constructor <;> rintro ⟨a, b, -⟩ <;> exact ⟨a, b, by have := this b; omega⟩
  obtain ⟨Rs, Ls, Cs, h2⟩ := h
  exact ⟨Rs, Ls, Cs, h1 ▸ h2⟩

lemma hasPart_line (d : ℕ) (F : YoungDiagram) (p q : ℕ) (hq : q ≤ F.rowLen 0) :
    HasPart d F p q (lineCost F p q) 0 := by
  obtain ⟨Rs, Ls, Cs, h1, h2⟩ := exists_partition (big F) F _ p q le_rfl
  have h3 := C_le_rows (d := big F) (F := F) p q
  have h4 : Rs.length = 0 := by
    by_contra h
    have h5 := Nat.le_mul_of_pos_right (big F) (Nat.pos_of_ne_zero h)
    unfold cost at h2
    have h6 : F.colLen 0 < big F := by unfold big; omega
    omega
  refine ⟨Rs, Ls, Cs, h1, h4.le, ?_⟩
  unfold cost lineCost at *
  rw [← h2, h4]
  simp

lemma HasPart.rows {p r q c s : ℕ} (h : HasPart d F (p + r) q c s) :
    HasPart d F p q (c + r) s := by
  induction r generalizing c with
  | zero => exact h
  | succ r ih => rw [show c + (r + 1) = c + 1 + r by omega]; exact ih h.row

lemma HasPart.cols {p r q c s : ℕ} (h : HasPart d F p q c s) :
    HasPart d F p (q + r) (c + r) s := by
  induction r with
  | zero => exact h
  | succ r ih => exact ih.col

/-- Step 1 of `thm:disk-reduction`: some optimal partition uses at most one rectangle. -/
theorem exists_partition_one_rect (hF : NoFastSlow F) (hd : 2 ≤ d) :
    ∃ Rs Ls Cs, IsPartition F.cells Rs Ls Cs ∧ Rs.length ≤ 1 ∧ cost d Rs Ls Cs = kappa d F := by
  have hreg : region F 0 (F.rowLen 0) = F.cells := by
    ext c
    rw [mem_region, YoungDiagram.mem_cells, ← Prod.mk.eta (p := c), YoungDiagram.mem_iff_lt_rowLen]
    have := F.rowLen_anti 0 c.1 (Nat.zero_le _)
    simp only
    omega
  have key : HasPart d F 0 (F.rowLen 0) (Cd d F 0 (F.rowLen 0)) 1 := by
    rcases cd_ge hF hd _ 0 (F.rowLen 0) le_rfl with h | ⟨i, t, -, h2, h3, h4, h5⟩
    · obtain ⟨Rs, Ls, Cs, h1, h2, h3⟩ := hasPart_line d F 0 (F.rowLen 0) le_rfl
      exact ⟨Rs, Ls, Cs, h1, by omega, h3.trans h⟩
    · have hiM := F.rowLen_anti 0 i (Nat.zero_le _)
      rw [min_eq_right hiM] at h5
      have h6 := (hasPart_line d F (F.colLen (t - 1)) t h3).rect h2
        (show i ≤ _ from (lt_colLen.2 (by omega)).le)
      have h7 := h6.cols (r := F.rowLen i - t)
      rw [Nat.add_sub_cancel' h4] at h7
      have h8 := h7.shrink le_rfl hiM
      rw [← zero_add i] at h8
      obtain ⟨Rs, Ls, Cs, h9, h10, h11⟩ := h8.rows
      refine ⟨Rs, Ls, Cs, h9, h10, h11.trans ?_⟩
      simp only [zero_add] at *
      omega
  obtain ⟨Rs, Ls, Cs, h1, h2, h3⟩ := key
  rw [hreg] at h1
  rw [← kappa_eq_C] at h3
  exact ⟨Rs, Ls, Cs, h1, h2, le_antisymm h3 (kappa_le_of_cover h1.toIsCover)⟩

end LatticeDisk.Radial
