import LatticeDisk.Ferrers.Greedy

/-!
# Geometric surplus and zero-surplus shapes

The identity for `δ`, the upper bound `κ_d ≤ min (N, M, B + d - 1)` for every shape, and
`κ_d = min (N, M, r + d - 1)` when `δ = 0`.
-/

namespace LatticeDisk.Ferrers

open Finset

variable {d : ℕ} {F : YoungDiagram}

/-- The drop `Δ_p = λ_p - λ_{p+1}`; the subtraction never truncates since `λ` is decreasing. -/
def drop (F : YoungDiagram) (p : ℕ) : ℕ := lam F p - lam F (p + 1)

theorem lam_eq_add_drop (F : YoungDiagram) (p : ℕ) : lam F p = lam F (p + 1) + drop F p := by
  have := lam_anti F (show p ≤ p + 1 by omega)
  unfold drop
  omega

theorem Pmax_le (F : YoungDiagram) : Pmax F ≤ F.colLen 0 + F.rowLen 0 :=
  Finset.sup_le fun p hp => Nat.add_le_add (mem_Icc.1 hp).2 (lam_le F p)

theorem Pmax_add_B (F : YoungDiagram) : Pmax F + B F = F.colLen 0 + F.rowLen 0 + 1 := by
  have := Pmax_le F
  unfold B
  omega

theorem le_Pmax {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ F.colLen 0) : p + lam F p ≤ Pmax F :=
  le_sup (f := fun p => p + lam F p) (mem_Icc.2 ⟨h1, h2⟩)

theorem exists_eq_Pmax (h : 0 < F.colLen 0) :
    ∃ p, 1 ≤ p ∧ p ≤ F.colLen 0 ∧ Pmax F = p + lam F p := by
  obtain ⟨p, hp, h2⟩ := exists_mem_eq_sup (Icc 1 (F.colLen 0)) ⟨1, mem_Icc.2 ⟨le_rfl, h⟩⟩
    fun p => p + lam F p
  exact ⟨p, (mem_Icc.1 hp).1, (mem_Icc.1 hp).2, h2⟩

/-- The sum minimised in the surplus identity. `drop F q - 1` is truncated subtraction, that is
`max (Δ_q - 1) 0`. -/
def surplusSum (F : YoungDiagram) (p : ℕ) : ℕ :=
  ∑ q ∈ Ico 1 p, (drop F q - 1) + ∑ q ∈ Ico p (F.colLen 0), if drop F q = 0 then 1 else 0

theorem lam_one_eq {p : ℕ} (hp : 1 ≤ p) : F.rowLen 0 = lam F p + ∑ q ∈ Ico 1 p, drop F q := by
  induction p, hp using Nat.le_induction with
  | base => simp [lam]
  | succ p hp ih => rw [sum_Ico_succ_top hp, ih, lam_eq_add_drop F p]; ring

theorem card_lengths {n : ℕ} (hn : 1 ≤ n) :
    ((Icc 1 n).image (lam F)).card + (∑ q ∈ Ico 1 n, if drop F q = 0 then 1 else 0) = n := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hins : Icc 1 (n + 1) = insert (n + 1) (Icc 1 n) := by ext; simp; omega
    rw [sum_Ico_succ_top hn, hins, image_insert]
    by_cases h : drop F n = 0
    · have h1 : lam F (n + 1) ∈ (Icc 1 n).image (lam F) := by
        refine mem_image.2 ⟨n, mem_Icc.2 ⟨hn, le_rfl⟩, ?_⟩
        rw [lam_eq_add_drop, h, add_zero]
      rw [insert_eq_of_mem h1, if_pos h]
      omega
    · have h1 : lam F (n + 1) ∉ (Icc 1 n).image (lam F) := by
        intro h2
        obtain ⟨q, hq, h3⟩ := mem_image.1 h2
        have h4 := lam_anti F (mem_Icc.1 hq).2
        have h5 := lam_eq_add_drop F n
        omega
      rw [card_insert_of_notMem h1, if_neg h]
      omega

theorem surplusSum_add {p : ℕ} (h1 : 1 ≤ p) (h2 : p ≤ F.colLen 0) :
    surplusSum F p + (p + lam F p) + numLengths F = F.colLen 0 + F.rowLen 0 + 1 := by
  have ha := lam_one_eq (F := F) h1
  have hb := card_lengths (F := F) (h1.trans h2)
  rw [← sum_Ico_consecutive _ h1 h2] at hb
  have hc : ∑ q ∈ Ico 1 p, (drop F q - 1) + (p - 1) =
      ∑ q ∈ Ico 1 p, drop F q + ∑ q ∈ Ico 1 p, if drop F q = 0 then 1 else 0 := by
    have : p - 1 = ∑ _q ∈ Ico 1 p, 1 := by simp
    rw [this, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> omega
  unfold surplusSum numLengths
  omega

/-- The surplus identity `eq:surplus-id`. -/
theorem delta_eq_inf (h : 0 < F.colLen 0) :
    delta F = ((Icc 1 (F.colLen 0)).inf' ⟨1, mem_Icc.2 ⟨le_rfl, h⟩⟩ (surplusSum F) : ℕ) := by
  obtain ⟨p, hp1, hp2, hp⟩ := exists_eq_Pmax h
  have h1 := surplusSum_add hp1 hp2
  have h2 := Pmax_add_B F
  have h3 : (Icc 1 (F.colLen 0)).inf' ⟨1, mem_Icc.2 ⟨le_rfl, h⟩⟩ (surplusSum F) =
      surplusSum F p := by
    refine le_antisymm (inf'_le _ (mem_Icc.2 ⟨hp1, hp2⟩)) (le_inf' _ _ fun q hq => ?_)
    have h4 := surplusSum_add (mem_Icc.1 hq).1 (mem_Icc.1 hq).2
    have h5 := le_Pmax (mem_Icc.1 hq).1 (mem_Icc.1 hq).2
    omega
  rw [h3]
  unfold delta
  omega

theorem delta_nonneg (h : 0 < F.colLen 0) : 0 ≤ delta F := by
  rw [delta_eq_inf h]; exact Int.natCast_nonneg _

/-- `δ = 0` exactly when no drop of at least `2` precedes a repeated row length. -/
theorem delta_eq_zero_iff (h : 0 < F.colLen 0) :
    delta F = 0 ↔
      ¬ ∃ p₁ p₂, 1 ≤ p₁ ∧ p₁ < p₂ ∧ p₂ < F.colLen 0 ∧ 2 ≤ drop F p₁ ∧ drop F p₂ = 0 := by
  rw [delta_eq_inf h]
  constructor
  · rintro h0 ⟨p₁, p₂, h1, h2, h3, h4, h5⟩
    obtain ⟨p, hp, hpe⟩ := exists_mem_eq_inf' ⟨1, mem_Icc.2 ⟨le_rfl, h⟩⟩ (surplusSum F)
    rw [hpe] at h0
    have h0' : surplusSum F p = 0 := by exact_mod_cast h0
    unfold surplusSum at h0'
    rw [Nat.add_eq_zero_iff, sum_eq_zero_iff, sum_eq_zero_iff] at h0'
    rcases Nat.lt_or_ge p₁ p with h6 | h6
    · have := h0'.1 p₁ (mem_Ico.2 ⟨h1, h6⟩)
      omega
    · have := h0'.2 p₂ (mem_Ico.2 ⟨by omega, h3⟩)
      simp [h5] at this
  · intro hno
    suffices hs : ∃ p, 1 ≤ p ∧ p ≤ F.colLen 0 ∧ surplusSum F p = 0 by
      obtain ⟨p, h1, h2, h3⟩ := hs
      have := inf'_le (surplusSum F) (mem_Icc.2 ⟨h1, h2⟩)
      rw [h3] at this
      exact_mod_cast Nat.le_zero.1 this
    set Z := (Ico 1 (F.colLen 0)).filter fun q => drop F q = 0 with hZ
    rcases Z.eq_empty_or_nonempty with h0 | h0
    · refine ⟨1, le_rfl, h, ?_⟩
      unfold surplusSum
      rw [Ico_self, sum_empty, zero_add]
      refine sum_eq_zero fun q hq => if_neg fun h1 => ?_
      have : q ∈ Z := mem_filter.2 ⟨hq, h1⟩
      simp [h0] at this
    · have hmem := mem_filter.1 (Z.max'_mem h0)
      set l := Z.max' h0
      have hl := mem_Ico.1 hmem.1
      refine ⟨l + 1, by omega, by omega, ?_⟩
      unfold surplusSum
      rw [Nat.add_eq_zero_iff]
      constructor
      · refine sum_eq_zero fun q hq => ?_
        have hq' := mem_Ico.1 hq
        rcases (show q ≤ l by omega).eq_or_lt with h1 | h1
        · simp [h1, hmem.2]
        · by_contra hc
          exact hno ⟨q, l, hq'.1, h1, hl.2, by omega, hmem.2⟩
      · refine sum_eq_zero fun q hq => if_neg fun h1 => ?_
        have hq' := mem_Ico.1 hq
        have : q ≤ l := Z.le_max' q (mem_filter.2 ⟨mem_Ico.2 ⟨by omega, hq'.2⟩, h1⟩)
        omega

/-! ### Upper bounds for every shape -/

theorem C_le_rows (p q : ℕ) : Cd d F p q ≤ F.colLen 0 - p := by
  induction h : F.colLen 0 - p generalizing p with
  | zero => rw [C_of_le _ (by omega)]
  | succ n ih => exact (C_row p q).trans (by have := ih (p + 1) (by omega); omega)

theorem C_le_cols (p q s : ℕ) : Cd d F p (q + s) ≤ s + Cd d F p q := by
  induction s with
  | zero => simp
  | succ s ih =>
    have := C_col (d := d) (F := F) p (q + (s + 1))
    rw [show q + (s + 1) - 1 = q + s by omega] at this
    omega

theorem kappa_le_numRows (d : ℕ) (F : YoungDiagram) : kappa d F ≤ F.colLen 0 := by
  rw [kappa_eq_C]; exact C_le_rows 0 _

theorem kappa_le_numCols (d : ℕ) (F : YoungDiagram) : kappa d F ≤ F.rowLen 0 := by
  rw [kappa_eq_C]
  simpa using C_le_cols (d := d) (F := F) 0 0 (F.rowLen 0)

/-- One maximal rectangle plus the remaining lines: `κ_d ≤ B + d - 1`. -/
theorem kappa_add_one_le (d : ℕ) (h : 0 < F.colLen 0) : kappa d F + 1 ≤ B F + d := by
  obtain ⟨p, hp1, hp2, hp⟩ := exists_eq_Pmax h
  have h1 := Pmax_add_B F
  have hpos := (lam_pos (F := F) hp1).2 hp2
  have hle := lam_le F p
  have h2 := C_le_cols (d := d) (F := F) 0 (lam F p) (F.rowLen 0 - lam F p)
  rw [Nat.add_sub_cancel' hle] at h2
  have h3 := C_rect (d := d) hpos hle
  have h4 := C_le_rows (d := d) (F := F) (F.colLen (lam F p - 1)) (lam F p)
  have h5 : p - 1 < F.colLen (lam F p - 1) := lt_colLen.2 (by unfold lam at hpos ⊢; omega)
  rw [kappa_eq_C]
  omega

/-! ### Zero-surplus shapes -/

/-- Number of distinct row lengths of the sub-shape on which `C_d(p, q)` runs. -/
def lens (F : YoungDiagram) (p q : ℕ) : ℕ :=
  ((Ico p (F.colLen 0)).image fun i => min (F.rowLen i) q).card

theorem lens_le_rows (p q : ℕ) : lens F p q ≤ F.colLen 0 - p :=
  card_image_le.trans (by simp)

theorem lens_le_rowLen {q : ℕ} (p : ℕ) (hq : 0 < q) : lens F p q ≤ F.rowLen p := by
  have : ((Ico p (F.colLen 0)).image fun i => min (F.rowLen i) q) ⊆ Icc 1 (F.rowLen p) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have h1 := F.rowLen_anti p i (mem_Ico.1 hi).1
    have h2 := (lt_colLen (F := F)).1 (mem_Ico.1 hi).2
    simp only [mem_Icc]
    omega
  simpa [lens] using card_le_card this

theorem lens_row (p q : ℕ) : lens F p q ≤ 1 + lens F (p + 1) q := by
  have : ((Ico p (F.colLen 0)).image fun i => min (F.rowLen i) q) ⊆
      insert (min (F.rowLen p) q)
        ((Ico (p + 1) (F.colLen 0)).image fun i => min (F.rowLen i) q) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    have hi' := mem_Ico.1 hi
    rcases hi'.1.eq_or_lt with h | h
    · rw [← h]; exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_Ico.2 ⟨h, hi'.2⟩))
  have h := (card_le_card this).trans (card_insert_le _ _)
  unfold lens
  omega

theorem lens_col (p q : ℕ) : lens F p q ≤ 1 + lens F p (q - 1) := by
  have : ((Ico p (F.colLen 0)).image fun i => min (F.rowLen i) q) ⊆
      insert q ((Ico p (F.colLen 0)).image fun i => min (F.rowLen i) (q - 1)) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rcases Nat.lt_or_ge (F.rowLen i) q with h | h
    · refine mem_insert_of_mem (mem_image.2 ⟨i, hi, ?_⟩)
      omega
    · rw [min_eq_right h]; exact mem_insert_self _ _
  have h := (card_le_card this).trans (card_insert_le _ _)
  unfold lens
  omega

theorem lens_rect {q : ℕ} (p : ℕ) (hq : 0 < q) :
    lens F p q ≤ 1 + lens F (F.colLen (q - 1)) q := by
  have : ((Ico p (F.colLen 0)).image fun i => min (F.rowLen i) q) ⊆
      insert q ((Ico (F.colLen (q - 1)) (F.colLen 0)).image fun i => min (F.rowLen i) q) := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    rcases Nat.lt_or_ge i (F.colLen (q - 1)) with h | h
    · have := lt_colLen.1 h
      rw [min_eq_right (by omega)]
      exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_image_of_mem _ (mem_Ico.2 ⟨h, (mem_Ico.1 hi).2⟩))
  have h := (card_le_card this).trans (card_insert_le _ _)
  unfold lens
  omega

/-- If the row lengths from row `p` on are distinct and at most `q`, there are `N - p` of them. -/
theorem lens_eq_rows {p q : ℕ} (hq : F.rowLen p ≤ q)
    (h : ∀ j, p ≤ j → j + 1 < F.colLen 0 → F.rowLen (j + 1) < F.rowLen j) :
    lens F p q = F.colLen 0 - p := by
  have hlt : ∀ a b, p ≤ a → a < b → b < F.colLen 0 → F.rowLen b < F.rowLen a := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact h a ha
    | succ b hab ih =>
      intro hb
      have hab' : a + 1 ≤ b := hab
      exact (h b (by omega) hb).trans (ih (by omega))
  unfold lens
  rw [card_image_of_injOn, Nat.card_Ico]
  intro a ha b hb hab
  have ha' := mem_Ico.1 (mem_coe.1 ha)
  have hb' := mem_Ico.1 (mem_coe.1 hb)
  have h1 := F.rowLen_anti p a ha'.1
  have h2 := F.rowLen_anti p b hb'.1
  simp only at hab
  rw [min_eq_left (h1.trans hq), min_eq_left (h2.trans hq)] at hab
  rcases lt_trichotomy a b with h3 | h3 | h3
  · have := hlt a b ha'.1 h3 hb'.2; omega
  · exact h3
  · have := hlt b a hb'.1 h3 ha'.2; omega

theorem le_C_of_no_drop (hd : 1 ≤ d)
    (hZ : ∀ i j, i < j → j + 1 < F.colLen 0 → F.rowLen (i + 1) + 2 ≤ F.rowLen i →
      F.rowLen (j + 1) < F.rowLen j) (n : ℕ) :
    ∀ p q, F.colLen 0 - p + q ≤ n →
      min (F.colLen 0 - p) (min (min q (F.rowLen p)) (lens F p q + d - 1)) ≤ Cd d F p q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hn
  by_cases h0 : F.colLen 0 ≤ p ∨ q = 0
  · omega
  push Not at h0
  have hq : 0 < q := by omega
  rcases Nat.lt_or_ge (F.rowLen p) q with hl | hl
  · have h1 := ih (F.colLen 0 - p + F.rowLen p) (by omega) p _ le_rfl
    have h2 : lens F p q = lens F p (F.rowLen p) := by
      unfold lens
      congr 1
      refine image_congr fun i hi => ?_
      have := F.rowLen_anti p i (mem_Ico.1 (mem_coe.1 hi)).1
      omega
    rw [C_shrink hl.le, h2]
    omega
  · have hp' : p < F.colLen (q - 1) := lt_colLen.2 (by omega)
    rw [C_step hq hl]
    refine le_min ?_ (le_min ?_ ?_)
    · have h1 := ih (F.colLen 0 - (p + 1) + q) (by omega) (p + 1) q le_rfl
      have h2 := lens_row (F := F) p q
      rcases Nat.lt_or_ge (F.rowLen (p + 1) + 1) q with h3 | h3
      · have h4 := lens_eq_rows (F := F) (p := p + 1) (q := q) (by omega)
          fun j hj hj' => hZ p j (by omega) hj' (by omega)
        have h5 := lens_le_rowLen (F := F) (p + 1) hq
        omega
      · omega
    · have h1 := ih (F.colLen 0 - p + (q - 1)) (by omega) p (q - 1) le_rfl
      have h2 := lens_col (F := F) p q
      omega
    · have h1 := ih (F.colLen 0 - F.colLen (q - 1) + q) (by omega) (F.colLen (q - 1)) q le_rfl
      have h2 := lens_rect (F := F) p hq
      have h3 := lens_le_rowLen (F := F) (F.colLen (q - 1)) hq
      have h4 := lens_le_rows (F := F) (F.colLen (q - 1)) q
      have h5 : F.rowLen (F.colLen (q - 1)) ≤ q - 1 := by
        by_contra hc
        exact lt_irrefl _ (lt_colLen.2 (not_le.1 hc))
      omega

theorem lens_zero (F : YoungDiagram) : lens F 0 (F.rowLen 0) = numLengths F := by
  unfold lens numLengths
  congr 1
  ext x
  simp only [mem_image, mem_Ico, mem_Icc, lam]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i + 1, by omega, by rw [min_eq_left (F.rowLen_anti 0 i (Nat.zero_le _))]; simp⟩
  · rintro ⟨i, hi, rfl⟩
    exact ⟨i - 1, by omega, min_eq_left (F.rowLen_anti 0 _ (Nat.zero_le _))⟩

theorem kappa_eq_of_delta_eq_zero (h : 0 < F.colLen 0) (hδ : delta F = 0) (hd : 1 ≤ d) :
    kappa d F = min (F.colLen 0) (min (F.rowLen 0) (numLengths F + d - 1)) := by
  have hno := (delta_eq_zero_iff h).1 hδ
  refine le_antisymm (le_min (kappa_le_numRows d F) (le_min (kappa_le_numCols d F) ?_)) ?_
  · have h1 := kappa_add_one_le (F := F) d h
    unfold delta at hδ
    omega
  · have h1 := le_C_of_no_drop (F := F) hd (fun i j hij hj h2 => by
      by_contra hc
      exact hno ⟨i + 1, j + 1, by omega, by omega, hj, by simp [drop, lam]; omega,
        by simp [drop, lam]; omega⟩) _ 0 (F.rowLen 0) le_rfl
    rw [lens_zero, min_self, Nat.sub_zero] at h1
    rw [kappa_eq_C]
    exact h1

end LatticeDisk.Ferrers
