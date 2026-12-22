import LatticeDisk.Ferrers.Shape

/-!
# Strong duality for Ferrers shapes

`μ_d = κ_d = C_d(0, M)`, also for covers, and the greedy recurrence attains the maximum.
-/

namespace LatticeDisk.Ferrers

open Finset

variable {d : ℕ} {F : YoungDiagram}

/-! ### Properties of the dynamic program -/

theorem C_of_le {p : ℕ} (q : ℕ) (h : F.colLen 0 ≤ p) : Cd d F p q = 0 := by
  rw [Cd, dif_pos (Or.inl h)]

@[simp] theorem C_zero_right (p : ℕ) : Cd d F p 0 = 0 := by rw [Cd, dif_pos (Or.inr rfl)]

theorem C_shrink {p q : ℕ} (h : F.rowLen p ≤ q) : Cd d F p q = Cd d F p (F.rowLen p) := by
  rcases h.eq_or_lt with h | h
  · rw [← h]
  · by_cases hp : F.colLen 0 ≤ p
    · rw [C_of_le _ hp, C_of_le _ hp]
    · rw [Cd, dif_neg (by omega), dif_pos h]

theorem C_step {p q : ℕ} (hq : 0 < q) (h : q ≤ F.rowLen p) :
    Cd d F p q =
      min (1 + Cd d F (p + 1) q) (min (1 + Cd d F p (q - 1)) (d + Cd d F (F.colLen (q - 1)) q)) := by
  have hp : p < F.colLen 0 := lt_colLen.2 (by omega)
  rw [Cd, dif_neg (by omega), dif_neg (by omega)]

theorem C_col (p q : ℕ) : Cd d F p q ≤ 1 + Cd d F p (q - 1) := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rcases Nat.lt_or_ge (F.rowLen p) q with h | h
  · rw [C_shrink h.le, C_shrink (show F.rowLen p ≤ q - 1 by omega)]
    omega
  · rw [C_step hq h]
    exact (min_le_right _ _).trans (min_le_left _ _)

theorem C_mono_aux (n : ℕ) : ∀ p q, F.colLen 0 - p + q ≤ n →
    Cd d F (p + 1) q ≤ Cd d F p q ∧ Cd d F p (q - 1) ≤ Cd d F p q := by
  induction n with
  | zero =>
    intro p q h
    rw [C_of_le _ (show F.colLen 0 ≤ p + 1 by omega), C_of_le _ (show F.colLen 0 ≤ p by omega),
      C_of_le _ (show F.colLen 0 ≤ p by omega)]
    simp
  | succ n ih =>
    have chain : ∀ a b q, a ≤ b → F.colLen 0 - a + q ≤ n → Cd d F b q ≤ Cd d F a q := by
      intro a b q hab
      induction b, hab using Nat.le_induction with
      | base => intro _; exact le_rfl
      | succ b hab ih2 => intro h; exact (ih b q (by omega)).1.trans (ih2 h)
    intro p q h
    by_cases hp : F.colLen 0 ≤ p
    · rw [C_of_le _ (show F.colLen 0 ≤ p + 1 by omega), C_of_le _ hp, C_of_le _ hp]
      simp
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · simp
    have hanti := F.rowLen_anti p (p + 1) (by omega)
    rcases Nat.lt_or_ge (F.rowLen p) q with hl | hl
    · constructor
      · rw [C_shrink hl.le, C_shrink (hanti.trans hl.le), ← C_shrink hanti]
        exact chain _ _ _ (by omega) (by omega)
      · rw [C_shrink hl.le, C_shrink (show F.rowLen p ≤ q - 1 by omega)]
    have hp' : p < F.colLen (q - 1) := lt_colLen.2 (by omega)
    constructor
    · rw [C_step hq hl]
      refine le_min (by omega) (le_min ?_ ?_)
      · have h1 := C_col (d := d) (F := F) (p + 1) q
        have h2 := (ih p (q - 1) (by omega)).1
        omega
      · rcases (show p + 1 ≤ F.colLen (q - 1) from hp').eq_or_lt with h1 | h1
        · rw [← h1]; omega
        · have h2 : q ≤ F.rowLen (p + 1) := by have := lt_colLen.1 h1; omega
          rw [C_step hq h2]
          exact (min_le_right _ _).trans (min_le_right _ _)
    · rcases Nat.eq_zero_or_pos (q - 1) with h0 | h0
      · rw [h0]; simp
      rw [C_step hq hl]
      refine le_min ?_ (le_min (by omega) ?_)
      · rw [C_step h0 (by omega)]
        have := (ih (p + 1) q (by omega)).2
        exact (min_le_left _ _).trans (by omega)
      · have h1 : Cd d F p (q - 1) ≤ d + Cd d F (F.colLen (q - 1 - 1)) (q - 1) := by
          rw [C_step h0 (by omega)]
          exact (min_le_right _ _).trans (min_le_right _ _)
        have h2 := chain (F.colLen (q - 1)) (F.colLen (q - 1 - 1)) (q - 1)
          (F.colLen_anti _ _ (by omega)) (by omega)
        have h3 := (ih (F.colLen (q - 1)) q (by omega)).2
        omega

theorem C_anti_left {p p' : ℕ} (q : ℕ) (h : p ≤ p') : Cd d F p' q ≤ Cd d F p q := by
  induction p', h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ((C_mono_aux _ b q le_rfl).1).trans ih

theorem C_mono_right (p : ℕ) {q q' : ℕ} (h : q ≤ q') : Cd d F p q ≤ Cd d F p q' := by
  induction q', h using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => exact ih.trans (C_mono_aux _ p (b + 1) le_rfl).2

theorem C_row (p q : ℕ) : Cd d F p q ≤ 1 + Cd d F (p + 1) q := by
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  rcases Nat.lt_or_ge (F.rowLen p) q with h | h
  · rw [C_shrink h.le]
    rcases Nat.eq_zero_or_pos (F.rowLen p) with h0 | h0
    · rw [h0]; simp
    · have := C_mono_right (d := d) (F := F) (p + 1) h.le
      rw [C_step h0 le_rfl]
      exact (min_le_left _ _).trans (by omega)
  · rw [C_step hq h]
    exact min_le_left _ _

theorem C_rect {p q : ℕ} (hq : 0 < q) (h : q ≤ F.rowLen p) :
    Cd d F p q ≤ d + Cd d F (F.colLen (q - 1)) q := by
  rw [C_step hq h]
  exact (min_le_right _ _).trans (min_le_right _ _)

/-! ### The dynamic program produces partitions -/

/-- The cells of `F` in rows from `p` on and in the first `q` columns. -/
def region (F : YoungDiagram) (p q : ℕ) : Finset (ℕ × ℕ) :=
  F.cells.filter fun c => p ≤ c.1 ∧ c.2 < q

theorem mem_region {p q : ℕ} {c : ℕ × ℕ} :
    c ∈ region F p q ↔ c.2 < F.rowLen c.1 ∧ p ≤ c.1 ∧ c.2 < q := by
  rw [region, mem_filter, YoungDiagram.mem_cells, ← YoungDiagram.mem_iff_lt_rowLen]

theorem IsCover.subset {A : Finset (ℕ × ℕ)} {Rs Ls Cs : List (Finset (ℕ × ℕ))}
    (h : IsCover A Rs Ls Cs) : ∀ P ∈ Rs ++ Ls ++ Cs, P ⊆ A := by
  intro P hP
  simp only [List.mem_append] at hP
  rcases hP with (hP | hP) | hP
  exacts [(h.rect P hP).1, (h.row P hP).1, (h.col P hP).1]

theorem pairwise_insert {A P : Finset (ℕ × ℕ)} {L L' : List (Finset (ℕ × ℕ))}
    (hperm : L'.Perm (P :: L)) (hL : L.Pairwise Disjoint) (hsub : ∀ Q ∈ L, Q ⊆ A)
    (hP : Disjoint P A) : L'.Pairwise Disjoint := by
  rw [hperm.pairwise_iff (fun h => h.symm), List.pairwise_cons]
  exact ⟨fun Q hQ => hP.mono_right (hsub Q hQ), hL⟩

theorem IsPartition.add_rect {A A' P : Finset (ℕ × ℕ)} {Rs Ls Cs : List (Finset (ℕ × ℕ))}
    (h : IsPartition A Rs Ls Cs) (hA : A' = P ∪ A) (hP : Disjoint P A)
    (hr : ∃ S T : Finset ℕ, P = S ×ˢ T) : IsPartition A' (P :: Rs) Ls Cs := by
  subst hA
  refine ⟨⟨?_, fun Q hQ => ⟨(h.row Q hQ).1.trans subset_union_right, (h.row Q hQ).2⟩,
    fun Q hQ => ⟨(h.col Q hQ).1.trans subset_union_right, (h.col Q hQ).2⟩, ?_⟩,
    pairwise_insert (by simp) h.disjoint h.subset hP⟩
  · intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact ⟨subset_union_left, hr⟩
    · exact ⟨(h.rect Q hQ).1.trans subset_union_right, (h.rect Q hQ).2⟩
  · intro c hc
    rcases mem_union.1 hc with hc | hc
    · exact ⟨P, by simp, hc⟩
    · obtain ⟨Q, hQ, hcQ⟩ := h.cover c hc
      exact ⟨Q, by simp only [List.cons_append, List.mem_cons]; exact Or.inr hQ, hcQ⟩

theorem IsPartition.add_row {A A' P : Finset (ℕ × ℕ)} {Rs Ls Cs : List (Finset (ℕ × ℕ))}
    (h : IsPartition A Rs Ls Cs) (hA : A' = P ∪ A) (hP : Disjoint P A)
    (hr : ∃ i, ∀ c ∈ P, c.1 = i) : IsPartition A' Rs (P :: Ls) Cs := by
  subst hA
  have hperm : (Rs ++ (P :: Ls) ++ Cs).Perm (P :: (Rs ++ Ls ++ Cs)) := by
    simp only [List.append_assoc, List.cons_append]
    exact List.perm_middle
  refine ⟨⟨fun Q hQ => ⟨(h.rect Q hQ).1.trans subset_union_right, (h.rect Q hQ).2⟩, ?_,
    fun Q hQ => ⟨(h.col Q hQ).1.trans subset_union_right, (h.col Q hQ).2⟩, ?_⟩,
    pairwise_insert hperm h.disjoint h.subset hP⟩
  · intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact ⟨subset_union_left, hr⟩
    · exact ⟨(h.row Q hQ).1.trans subset_union_right, (h.row Q hQ).2⟩
  · intro c hc
    rcases mem_union.1 hc with hc | hc
    · exact ⟨P, by simp, hc⟩
    · obtain ⟨Q, hQ, hcQ⟩ := h.cover c hc
      exact ⟨Q, hperm.mem_iff.2 (List.mem_cons_of_mem _ hQ), hcQ⟩

theorem IsPartition.add_col {A A' P : Finset (ℕ × ℕ)} {Rs Ls Cs : List (Finset (ℕ × ℕ))}
    (h : IsPartition A Rs Ls Cs) (hA : A' = P ∪ A) (hP : Disjoint P A)
    (hr : ∃ j, ∀ c ∈ P, c.2 = j) : IsPartition A' Rs Ls (P :: Cs) := by
  subst hA
  have hperm : (Rs ++ Ls ++ (P :: Cs)).Perm (P :: (Rs ++ Ls ++ Cs)) := List.perm_middle
  refine ⟨⟨fun Q hQ => ⟨(h.rect Q hQ).1.trans subset_union_right, (h.rect Q hQ).2⟩,
    fun Q hQ => ⟨(h.row Q hQ).1.trans subset_union_right, (h.row Q hQ).2⟩, ?_, ?_⟩,
    pairwise_insert hperm h.disjoint h.subset hP⟩
  · intro Q hQ
    rcases List.mem_cons.1 hQ with rfl | hQ
    · exact ⟨subset_union_left, hr⟩
    · exact ⟨(h.col Q hQ).1.trans subset_union_right, (h.col Q hQ).2⟩
  · intro c hc
    rcases mem_union.1 hc with hc | hc
    · exact ⟨P, by simp, hc⟩
    · obtain ⟨Q, hQ, hcQ⟩ := h.cover c hc
      exact ⟨Q, hperm.mem_iff.2 (List.mem_cons_of_mem _ hQ), hcQ⟩

theorem exists_partition (d : ℕ) (F : YoungDiagram) (n : ℕ) : ∀ p q, F.colLen 0 - p + q ≤ n →
    ∃ Rs Ls Cs, IsPartition (region F p q) Rs Ls Cs ∧ cost d Rs Ls Cs = Cd d F p q := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro p q hn
  by_cases h0 : F.colLen 0 ≤ p ∨ q = 0
  · refine ⟨[], [], [], ⟨⟨by simp, by simp, by simp, ?_⟩, by simp⟩, ?_⟩
    · intro c hc
      rw [mem_region] at hc
      have : c.1 < F.colLen 0 := lt_colLen.2 (by omega)
      omega
    · rw [Cd, dif_pos h0]; simp [cost]
  push Not at h0
  rcases Nat.lt_or_ge (F.rowLen p) q with hl | hl
  · obtain ⟨Rs, Ls, Cs, h1, h2⟩ := ih (F.colLen 0 - p + F.rowLen p) (by omega) p _ le_rfl
    refine ⟨Rs, Ls, Cs, ?_, by rw [h2, C_shrink hl.le]⟩
    convert h1 using 1
    ext c
    rw [mem_region, mem_region]
    constructor
    · rintro ⟨a, b, -⟩; exact ⟨a, b, a.trans_le (F.rowLen_anti _ _ b)⟩
    · rintro ⟨a, b, c⟩; exact ⟨a, b, c.trans hl⟩
  have hq : 0 < q := by omega
  have hp' : p < F.colLen (q - 1) := lt_colLen.2 (by omega)
  have hC := C_step (d := d) hq hl
  rcases min_choice (1 + Cd d F (p + 1) q)
    (min (1 + Cd d F p (q - 1)) (d + Cd d F (F.colLen (q - 1)) q)) with hm | hm
  · obtain ⟨Rs, Ls, Cs, h1, h2⟩ := ih (F.colLen 0 - (p + 1) + q) (by omega) (p + 1) q le_rfl
    refine ⟨Rs, (region F p q).filter (fun c => c.1 = p) :: Ls, Cs,
      h1.add_row ?_ ?_ ⟨p, fun c hc => (mem_filter.1 hc).2⟩, ?_⟩
    · ext c
      simp only [mem_union, mem_filter, mem_region]
      omega
    · rw [disjoint_left]
      intro c hc hc'
      simp only [mem_filter, mem_region] at hc hc'
      omega
    · rw [hC, hm, ← h2]; simp [cost]; ring
  rcases min_choice (1 + Cd d F p (q - 1)) (d + Cd d F (F.colLen (q - 1)) q) with hm' | hm'
  · obtain ⟨Rs, Ls, Cs, h1, h2⟩ := ih (F.colLen 0 - p + (q - 1)) (by omega) p (q - 1) le_rfl
    refine ⟨Rs, Ls, (region F p q).filter (fun c => c.2 = q - 1) :: Cs,
      h1.add_col ?_ ?_ ⟨q - 1, fun c hc => (mem_filter.1 hc).2⟩, ?_⟩
    · ext c
      simp only [mem_union, mem_filter, mem_region]
      omega
    · rw [disjoint_left]
      intro c hc hc'
      simp only [mem_filter, mem_region] at hc hc'
      omega
    · rw [hC, hm, hm', ← h2]; simp [cost]; ring
  · obtain ⟨Rs, Ls, Cs, h1, h2⟩ :=
      ih (F.colLen 0 - F.colLen (q - 1) + q) (by omega) (F.colLen (q - 1)) q le_rfl
    refine ⟨(Ico p (F.colLen (q - 1)) ×ˢ range q) :: Rs, Ls, Cs, h1.add_rect ?_ ?_ ⟨_, _, rfl⟩, ?_⟩
    · ext c
      have := lt_colLen (F := F) (p := c.1) (j := q - 1)
      simp only [mem_union, mem_product, mem_Ico, mem_range, mem_region]
      omega
    · rw [disjoint_left]
      intro c hc hc'
      simp only [mem_product, mem_Ico, mem_range, mem_region] at hc hc'
      omega
    · rw [hC, hm, hm', ← h2]; simp [cost]; ring

theorem exists_partition_eq_C (d : ℕ) (F : YoungDiagram) :
    ∃ Rs Ls Cs, IsPartition F.cells Rs Ls Cs ∧ cost d Rs Ls Cs = Cd d F 0 (F.rowLen 0) := by
  have h : region F 0 (F.rowLen 0) = F.cells := by
    ext c
    rw [mem_region, YoungDiagram.mem_cells, ← Prod.mk.eta (p := c), YoungDiagram.mem_iff_lt_rowLen]
    have := F.rowLen_anti 0 c.1 (Nat.zero_le _)
    simp only
    omega
  obtain ⟨Rs, Ls, Cs, h1, h2⟩ := exists_partition d F _ 0 (F.rowLen 0) le_rfl
  exact ⟨Rs, Ls, Cs, h ▸ h1, h2⟩

/-! ### Weak duality -/

theorem card_filter_exists_le {k w : ℕ} (f : Fin k → ℕ × ℕ) (L : List (Finset (ℕ × ℕ)))
    (h : ∀ P ∈ L, (univ.filter fun t => f t ∈ P).card ≤ w) :
    (univ.filter fun t => ∃ P ∈ L, f t ∈ P).card ≤ w * L.length := by
  induction L with
  | nil => simp
  | cons P L ih =>
    have h1 : (univ.filter fun t => ∃ Q ∈ P :: L, f t ∈ Q) =
        (univ.filter fun t => f t ∈ P) ∪ univ.filter fun t => ∃ Q ∈ L, f t ∈ Q := by
      ext t; simp
    rw [h1, List.length_cons, mul_add, mul_one]
    have h2 := h P (by simp)
    have h3 := ih fun Q hQ => h Q (List.mem_cons_of_mem _ hQ)
    exact (card_union_le _ _).trans (by omega)

/-- A cover costs at least the size of any packing. -/
theorem IsPacking.le_cost {k : ℕ} {i γ : Fin k → ℕ} (hp : IsPacking d F k i γ)
    {Rs Ls Cs : List (Finset (ℕ × ℕ))} (hc : IsCover F.cells Rs Ls Cs) :
    k ≤ cost d Rs Ls Cs := by
  have hR := card_filter_exists_le (w := d) (fun t => (i t, γ t)) Rs (by
    intro P hP
    obtain ⟨hsub, S, T, rfl⟩ := hc.rect P hP
    set Z := univ.filter fun t => (i t, γ t) ∈ S ×ˢ T with hZ
    rcases Z.eq_empty_or_nonempty with h0 | h0
    · simp [h0]
    have hmin := Z.min'_mem h0
    set a := Z.min' h0
    have hle : Z.card ≤ (Ico (a : ℕ) (a + d)).card := by
      refine card_le_card_of_injOn (fun t => (t : ℕ)) ?_ fun _ _ _ _ h => Fin.ext h
      intro t ht
      have hat : a ≤ t := Z.min'_le t ht
      have hat' : (a : ℕ) ≤ t := hat
      simp only [coe_Ico, Set.mem_Ico]
      refine ⟨hat, ?_⟩
      by_contra hcon
      push Not at hcon
      have h1 : (i t, γ a) ∈ F := hsub (mem_product.2
        ⟨(mem_product.1 (mem_filter.1 ht).2).1, (mem_product.1 (mem_filter.1 hmin).2).2⟩)
      let s : Fin k := ⟨t - d, by omega⟩
      have hs : a ≤ s := by change (a : ℕ) ≤ t - d; omega
      exact hp.notMem s t (by simp only [s]; omega)
        (F.up_left_mem le_rfl (hp.strictAnti.antitone hs) h1)
    simpa using hle)
  have hL := card_filter_exists_le (w := 1) (fun t => (i t, γ t)) Ls (by
    intro P hP
    obtain ⟨-, a, ha⟩ := hc.row P hP
    refine card_le_one.2 fun s hs t ht => hp.strictMono.injective ?_
    exact (ha _ (mem_filter.1 hs).2).trans (ha _ (mem_filter.1 ht).2).symm)
  have hC := card_filter_exists_le (w := 1) (fun t => (i t, γ t)) Cs (by
    intro P hP
    obtain ⟨-, a, ha⟩ := hc.col P hP
    refine card_le_one.2 fun s hs t ht => hp.strictAnti.injective ?_
    exact (ha _ (mem_filter.1 hs).2).trans (ha _ (mem_filter.1 ht).2).symm)
  have hU : (univ : Finset (Fin k)) ⊆
      ((univ.filter fun t => ∃ P ∈ Rs, (i t, γ t) ∈ P) ∪
        (univ.filter fun t => ∃ P ∈ Ls, (i t, γ t) ∈ P)) ∪
        (univ.filter fun t => ∃ P ∈ Cs, (i t, γ t) ∈ P) := by
    intro t _
    obtain ⟨P, hP, ht⟩ := hc.cover _ ((YoungDiagram.mem_cells _).2 (hp.mem t))
    simp only [List.mem_append] at hP
    simp only [mem_union, mem_filter, mem_univ, true_and]
    rcases hP with (hP | hP) | hP
    exacts [Or.inl (Or.inl ⟨P, hP, ht⟩), Or.inl (Or.inr ⟨P, hP, ht⟩), Or.inr ⟨P, hP, ht⟩]
  have h1 := card_le_card hU
  have h2 := (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le
    (univ.filter fun t => ∃ P ∈ Rs, (i t, γ t) ∈ P)
    (univ.filter fun t => ∃ P ∈ Ls, (i t, γ t) ∈ P))
    (univ.filter fun t => ∃ P ∈ Cs, (i t, γ t) ∈ P).card)
  rw [card_univ, Fintype.card_fin] at h1
  unfold cost
  omega

/-! ### Strong duality -/

theorem exists_row_level {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ Cd d F 0 (F.rowLen 0)) :
    ∃ p, Cd d F p (F.rowLen 0) = l ∧ Cd d F (p + 1) (F.rowLen 0) = l - 1 := by
  have hex : ∃ p, Cd d F p (F.rowLen 0) < l := ⟨F.colLen 0, by rw [C_of_le _ le_rfl]; omega⟩
  have h3 := Nat.find_spec hex
  rcases hp : Nat.find hex with _ | p
  · rw [hp] at h3; omega
  · rw [hp] at h3
    have h4 := Nat.find_min hex (m := p) (by omega)
    have h5 := C_row (d := d) (F := F) p (F.rowLen 0)
    exact ⟨p, by omega, by omega⟩

theorem exists_col_level {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ Cd d F 0 (F.rowLen 0)) :
    ∃ q, Cd d F 0 (q + 1) = l ∧ Cd d F 0 q = l - 1 := by
  have hex : ∃ q, l ≤ Cd d F 0 q := ⟨_, h2⟩
  have h3 := Nat.find_spec hex
  rcases hq : Nat.find hex with _ | q
  · rw [hq] at h3; simp at h3; omega
  · rw [hq] at h3
    have h4 := Nat.find_min hex (m := q) (by omega)
    have h5 := C_col (d := d) (F := F) 0 (q + 1)
    simp only [Nat.add_sub_cancel] at h5
    exact ⟨q, by omega, by omega⟩

theorem exists_packing_eq_C (d : ℕ) (F : YoungDiagram) :
    ∃ i γ, IsPacking d F (Cd d F 0 (F.rowLen 0)) i γ := by
  set k := Cd d F 0 (F.rowLen 0) with hk
  have hr : ∀ t : Fin k, ∃ p, Cd d F p (F.rowLen 0) = k - t ∧
      Cd d F (p + 1) (F.rowLen 0) = k - t - 1 := fun t => exists_row_level (by omega) (by omega)
  have hc : ∀ t : Fin k, ∃ q, Cd d F 0 (q + 1) = k - t ∧ Cd d F 0 q = k - t - 1 :=
    fun t => exists_col_level (by omega) (by omega)
  choose i hi hi' using hr
  choose γ hγ hγ' using hc
  refine ⟨i, γ, ⟨?_, ?_, ?_, ?_⟩⟩
  · intro s t hst
    have hst' : (s : ℕ) < t := hst
    by_contra hcon
    have := C_anti_left (d := d) (F := F) (F.rowLen 0) (not_lt.1 hcon)
    rw [hi, hi] at this
    omega
  · intro s t hst
    have hst' : (s : ℕ) < t := hst
    by_contra hcon
    have := C_mono_right (d := d) (F := F) 0 (Nat.add_le_add_right (not_lt.1 hcon) 1)
    rw [hγ, hγ] at this
    omega
  · intro t
    rw [YoungDiagram.mem_iff_lt_rowLen]
    by_contra hcon
    have h1 := C_shrink (d := d) (F.rowLen_anti 0 (i t) (Nat.zero_le _))
    have h2 := C_anti_left (d := d) (F := F) (F.rowLen (i t)) (Nat.zero_le (i t))
    have h3 := C_mono_right (d := d) (F := F) 0 (not_lt.1 hcon)
    rw [hi] at h1
    rw [hγ'] at h3
    omega
  · intro s t hst hmem
    rw [YoungDiagram.mem_iff_lt_rowLen] at hmem
    have hM := F.rowLen_anti 0 (i t) (Nat.zero_le _)
    have h1 := C_rect (d := d) (F := F) (p := 0) (q := γ s + 1) (by omega) (by omega)
    have h2 : i t + 1 ≤ F.colLen (γ s + 1 - 1) := lt_colLen.2 (by simpa using hmem)
    have h3 := C_anti_left (d := d) (F := F) (γ s + 1) h2
    have h4 := C_mono_right (d := d) (F := F) (i t + 1) (show γ s + 1 ≤ F.rowLen 0 by omega)
    rw [hγ] at h1
    rw [hi'] at h4
    omega

theorem kappa_eq_C (d : ℕ) (F : YoungDiagram) : kappa d F = Cd d F 0 (F.rowLen 0) := by
  obtain ⟨i, γ, hp⟩ := exists_packing_eq_C d F
  obtain ⟨Rs, Ls, Cs, h1, h2⟩ := exists_partition_eq_C d F
  refine le_antisymm (Nat.sInf_le ⟨Rs, Ls, Cs, h1, h2.symm⟩)
    (le_csInf ⟨_, Rs, Ls, Cs, h1, rfl⟩ ?_)
  rintro n ⟨Rs, Ls, Cs, h, rfl⟩
  exact hp.le_cost h.toIsCover

theorem kappaCover_eq_C (d : ℕ) (F : YoungDiagram) : kappaCover d F = Cd d F 0 (F.rowLen 0) := by
  obtain ⟨i, γ, hp⟩ := exists_packing_eq_C d F
  obtain ⟨Rs, Ls, Cs, h1, h2⟩ := exists_partition_eq_C d F
  refine le_antisymm (Nat.sInf_le ⟨Rs, Ls, Cs, h1.toIsCover, h2.symm⟩)
    (le_csInf ⟨_, Rs, Ls, Cs, h1.toIsCover, rfl⟩ ?_)
  rintro n ⟨Rs, Ls, Cs, h, rfl⟩
  exact hp.le_cost h

theorem IsPacking.le_C {k : ℕ} {i γ : Fin k → ℕ} (hp : IsPacking d F k i γ) :
    k ≤ Cd d F 0 (F.rowLen 0) := by
  obtain ⟨Rs, Ls, Cs, h1, h2⟩ := exists_partition_eq_C d F
  exact h2 ▸ hp.le_cost h1.toIsCover

theorem mu_isGreatest (d : ℕ) (F : YoungDiagram) :
    IsGreatest {k | ∃ i γ, IsPacking d F k i γ} (Cd d F 0 (F.rowLen 0)) :=
  ⟨exists_packing_eq_C d F, by rintro k ⟨i, γ, h⟩; exact h.le_C⟩

theorem mu_eq_C (d : ℕ) (F : YoungDiagram) : mu d F = Cd d F 0 (F.rowLen 0) :=
  (mu_isGreatest d F).csSup_eq

/-- The minimum defining `κ_d` is attained. -/
theorem exists_partition_eq_kappa (d : ℕ) (F : YoungDiagram) :
    ∃ Rs Ls Cs, IsPartition F.cells Rs Ls Cs ∧ cost d Rs Ls Cs = kappa d F := by
  rw [kappa_eq_C]; exact exists_partition_eq_C d F

theorem kappa_le_of_cover {Rs Ls Cs : List (Finset (ℕ × ℕ))} (h : IsCover F.cells Rs Ls Cs) :
    kappa d F ≤ cost d Rs Ls Cs := by
  rw [kappa_eq_C, ← kappaCover_eq_C]
  exact Nat.sInf_le ⟨Rs, Ls, Cs, h, rfl⟩

theorem IsPacking.le_kappa {k : ℕ} {i γ : Fin k → ℕ} (hp : IsPacking d F k i γ) :
    k ≤ kappa d F := by
  rw [kappa_eq_C]; exact hp.le_C

theorem kappa_mono (F : YoungDiagram) {d d' : ℕ} (h : d ≤ d') : kappa d F ≤ kappa d' F := by
  obtain ⟨Rs, Ls, Cs, h1, h2⟩ := exists_partition_eq_kappa d' F
  refine (kappa_le_of_cover h1.toIsCover).trans (h2 ▸ ?_)
  unfold cost
  gcongr

/-- The paper's convention `κ_0 := 0` agrees with the definition. -/
theorem kappa_zero (F : YoungDiagram) : kappa 0 F = 0 := by
  obtain ⟨i, γ, hp⟩ := exists_packing_eq_C 0 F
  rw [kappa_eq_C]
  by_contra h
  exact hp.notMem ⟨0, Nat.pos_of_ne_zero h⟩ ⟨0, Nat.pos_of_ne_zero h⟩ rfl (hp.mem _)

/-- With `β_t` the length of row `t` of the sub-shape `F[I, J]` of a packing (`t` numbered from
`0`), `k - t ≤ β_t ≤ k + d - 1 - t`; in the paper's numbering, `k + 1 - t ≤ β_t ≤ k + d - t`. -/
theorem IsPacking.rowLen_bounds {k : ℕ} {i γ : Fin k → ℕ} (hp : IsPacking d F k i γ)
    (t : Fin k) :
    k ≤ (univ.filter fun s => (i t, γ s) ∈ F).card + t ∧
      (univ.filter fun s => (i t, γ s) ∈ F).card + t + 1 ≤ k + d := by
  constructor
  · have h1 : (Ici t).card ≤ (univ.filter fun s => (i t, γ s) ∈ F).card :=
      card_le_card fun s hs => mem_filter.2 ⟨mem_univ _,
        F.up_left_mem le_rfl (hp.strictAnti.antitone (mem_Ici.1 hs)) (hp.mem t)⟩
    rw [Fin.card_Ici] at h1
    omega
  · have hd : 0 < d := by
      by_contra h
      exact hp.notMem t t (by omega) (hp.mem t)
    have h1 : (univ.filter fun s => (i t, γ s) ∈ F).card ≤ (Ico ((t : ℕ) + 1 - d) k).card := by
      refine card_le_card_of_injOn (fun s => (s : ℕ)) ?_ fun _ _ _ _ h => Fin.ext h
      intro s hs
      simp only [coe_Ico, Set.mem_Ico]
      refine ⟨?_, s.2⟩
      by_contra hcon
      let s' : Fin k := ⟨t - d, by omega⟩
      have hs' : s ≤ s' := by change (s : ℕ) ≤ t - d; omega
      exact hp.notMem s' t (by simp only [s']; omega)
        (F.up_left_mem le_rfl (hp.strictAnti.antitone hs') (mem_filter.1 hs).2)
    rw [Nat.card_Ico] at h1
    omega

end LatticeDisk.Ferrers
