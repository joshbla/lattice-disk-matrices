import LatticeDisk.Corners
import LatticeDisk.Support.Outlines

/-!
# Outline indicator ranks do not depend on the field (`prop:outline-indicator`(a))

In each column of an outline or annulus the occupied rows form an interval when rows are ordered by
their distance `|i - a|` to the centre. A `0/1` matrix whose columns are intervals of one ordering
has the same rank over every field. This holds at every centre and every real radius. The paper argues
through total unimodularity instead.
-/

open Matrix
open Module (finrank finrank_eq_rank)

namespace LatticeDisk

/-- The `0/1` indicator matrix of a set of lattice points. -/
noncomputable def indicator (F : Type*) [Zero F] [One F] (S : Set (ℤ × ℤ)) : Matrix ℤ ℤ F := by
  classical exact fun i j => if (i, j) ∈ S then 1 else 0

lemma indicator_support (F : Type*) [Zero F] [One F] (ρ a b : ℝ) :
    indicator F (support ρ a b) = disk F ρ a b := rfl

section Intervals

variable {ι : Type*} (c : ι → ℕ)

/-- The indicator of `p.1 ≤ c i < p.2`. -/
def iv (F : Type*) [Zero F] [One F] (p : ℕ × ℕ) : ι → F :=
  fun i => if p.1 ≤ c i ∧ c i < p.2 then 1 else 0

lemma iv_add (F : Type*) [Field F] {l m h : ℕ} (h1 : l ≤ m) (h2 : m ≤ h) :
    iv c F (l, m) + iv c F (m, h) = iv c F (l, h) := by
  ext i
  simp only [iv, Pi.add_apply]
  split_ifs <;> first | omega | simp

lemma linearIndependent_iv (F : Type*) [Field F] {E : Finset (ℕ × ℕ)} (hE : ∀ p ∈ E, p.1 < p.2)
    (hs : ∀ p ∈ E, ∀ k, p.1 ≤ k → k < p.2 → ∃ i, c i = k)
    (hinj : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) :
    LinearIndependent F fun p : E => iv c F p.1 := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  suffices h : ∀ n, ∀ p : E, p.1.1 = n → g p = 0 from fun p => h _ p rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hp
    obtain ⟨i, hi⟩ := hs p.1 p.2 p.1.1 le_rfl (hE _ p.2)
    have h1 := congrFun hg i
    rw [Finset.sum_apply, Finset.sum_eq_single p] at h1
    · simpa [iv, hi, hE _ p.2] using h1
    · intro q _ hqp
      rcases lt_trichotomy q.1.1 p.1.1 with h | h | h
      · simp [ih _ (hp ▸ h) q rfl]
      · exact absurd (Subtype.ext (hinj _ q.2 _ p.2 h)) hqp
      · simp [iv, hi, not_le.2 h]
    · simp

lemma span_card (L : Type*) [Field L] {E : Finset (ℕ × ℕ)} (hE : ∀ p ∈ E, p.1 < p.2)
    (hs : ∀ p ∈ E, ∀ k, p.1 ≤ k → k < p.2 → ∃ i, c i = k)
    (hinj : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q) :
    finrank L (Submodule.span L (iv c L '' (E : Set (ℕ × ℕ)))) = E.card := by
  have := finrank_span_eq_card (linearIndependent_iv c L hE hs hinj)
  rw [Set.image_eq_range]
  simpa using this

lemma span_eq {E : Finset (ℕ × ℕ)} (L : Type*) [Field L] {p q : ℕ × ℕ} (hp : p ∈ E)
    (hq : q ∈ E) (h2 : p ≠ q) (h1 : p.1 = q.1) (hlt : p.2 < q.2) (hp' : p.1 < p.2) :
    Submodule.span L (iv c L '' (E : Set (ℕ × ℕ))) =
      Submodule.span L (iv c L '' ((insert (p.2, q.2) (E.erase q) : Finset (ℕ × ℕ)) :
        Set (ℕ × ℕ))) := by
  have hadd : iv c L p + iv c L (p.2, q.2) = iv c L q := by
    have := iv_add c L (l := p.1) hp'.le hlt.le
    rwa [show (p.1, q.2) = q from Prod.ext h1 rfl] at this
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxq : x = q
    · subst hxq
      rw [← hadd]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨p, ?_, rfl⟩)
        (Submodule.subset_span ⟨_, Finset.mem_insert_self _ _, rfl⟩)
      exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h2, hp⟩)
    · exact Submodule.subset_span
        ⟨x, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxq, hx⟩), rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rcases Finset.mem_insert.1 hx with rfl | hx
    · rw [← eq_sub_iff_add_eq'] at hadd
      rw [hadd]
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨q, hq, rfl⟩)
        (Submodule.subset_span ⟨p, hp, rfl⟩)
    · exact Submodule.subset_span ⟨x, Finset.mem_of_mem_erase hx, rfl⟩

/-- The span of a family of interval indicators has the same dimension over every field. -/
theorem finrank_span_iv (F K : Type*) [Field F] [Field K] (N : ℕ) : ∀ E : Finset (ℕ × ℕ),
    (∑ p ∈ E, (p.2 - p.1)) ≤ N → (∀ p ∈ E, p.1 < p.2) →
    (∀ p ∈ E, ∀ k, p.1 ≤ k → k < p.2 → ∃ i, c i = k) →
    finrank F (Submodule.span F (iv c F '' (E : Set (ℕ × ℕ)))) =
      finrank K (Submodule.span K (iv c K '' (E : Set (ℕ × ℕ)))) := by
  classical
  induction N with
  | zero =>
    intro E hN hE _
    have : E = ∅ := by
      by_contra h
      obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.2 h
      have := Finset.single_le_sum (f := fun p : ℕ × ℕ => p.2 - p.1) (fun _ _ => Nat.zero_le _) hp
      have := hE p hp
      omega
    subst this
    rw [Finset.coe_empty, Set.image_empty, Set.image_empty, Submodule.span_empty,
      Submodule.span_empty, finrank_bot, finrank_bot]
  | succ N ih =>
    intro E hN hE hs
    by_cases hinj : ∀ p ∈ E, ∀ q ∈ E, p.1 = q.1 → p = q
    · rw [span_card c F hE hs hinj, span_card c K hE hs hinj]
    · push Not at hinj
      obtain ⟨p, hp, q, hq, h1, h2⟩ := hinj
      wlog hlt : p.2 < q.2 generalizing p q
      · refine this q hq p hp h1.symm h2.symm (lt_of_le_of_ne (not_lt.1 hlt) fun h => ?_)
        exact h2 (Prod.ext h1 h.symm)
      have hp' := hE p hp
      have hq' := hE q hq
      set E' := insert (p.2, q.2) (E.erase q) with hE'
      have hsum : ∑ x ∈ E', (x.2 - x.1) ≤ N := by
        have a1 : ∑ x ∈ E', (x.2 - x.1) ≤ (q.2 - p.2) + ∑ x ∈ E.erase q, (x.2 - x.1) := by
          by_cases hm : (p.2, q.2) ∈ E.erase q
          · rw [hE', Finset.insert_eq_of_mem hm]; exact Nat.le_add_left _ _
          · rw [hE', Finset.sum_insert hm]
        have a2 := Finset.add_sum_erase E (fun x : ℕ × ℕ => x.2 - x.1) hq
        omega
      rw [span_eq c F hp hq h2 h1 hlt hp', span_eq c K hp hq h2 h1 hlt hp']
      refine ih E' hsum ?_ ?_
      · intro x hx
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hlt
        · exact hE x (Finset.mem_of_mem_erase hx)
      · intro x hx k hk1 hk2
        rcases Finset.mem_insert.1 hx with rfl | hx
        · exact hs q hq k (by change p.2 ≤ k at hk1; omega) hk2
        · exact hs x (Finset.mem_of_mem_erase hx) k hk1 hk2

end Intervals

/-- `eRank` is the dimension of the column span when that is finite. -/
lemma eRank_eq_finrank {F : Type*} [Field F] {α β : Type*} (A : Matrix α β F)
    [Module.Finite F (Submodule.span F (Set.range A.col))] :
    A.eRank = finrank F (Submodule.span F (Set.range A.col)) := by
  rw [Matrix.eRank, Matrix.cRank, ← finrank_eq_rank]
  simp

lemma span_col {S : Set (ℤ × ℤ)} (hS : S.Finite) {c : ℤ → ℕ} {g : ℤ → ℕ × ℕ}
    (hg3 : ∀ j, (∃ i, (i, j) ∈ S) → ∀ i, (i, j) ∈ S ↔ (g j).1 ≤ c i ∧ c i < (g j).2)
    {E : Finset (ℕ × ℕ)} (hE : E = hS.toFinset.image fun p => g p.2)
    {L : Type*} [Field L] : Submodule.span L (Set.range (indicator L S).col) =
    Submodule.span L (iv c L '' (E : Set (ℕ × ℕ))) := by
  have h1 : ∀ j, (∃ i, (i, j) ∈ S) → (indicator L S).col j = iv c L (g j) := by
    intro j hj
    ext i
    simp only [Matrix.col, Matrix.transpose_apply, indicator, iv, hg3 j hj i]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_cases hj : ∃ i, (i, j) ∈ S
    · obtain ⟨i, hi⟩ := hj
      rw [h1 j ⟨i, hi⟩]
      refine Submodule.subset_span ⟨g j, ?_, rfl⟩
      rw [hE]
      exact Finset.mem_image.2 ⟨(i, j), hS.mem_toFinset.2 hi, rfl⟩
    · have : (indicator L S).col j = 0 := by
        ext i
        exact if_neg fun h => hj ⟨i, h⟩
      rw [this]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [hE] at hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    rw [← h1 p.2 ⟨p.1, hS.mem_toFinset.1 hp⟩]
    exact Submodule.subset_span ⟨p.2, rfl⟩

/-- If the columns of a finite pattern are intervals for the preorder `d` on rows, then the rank of
its indicator matrix is the same over every field. -/
theorem eRank_indicator_of_interval {S : Set (ℤ × ℤ)} (hS : S.Finite) (d : ℤ → ℝ)
    (hd : ∀ i i' i'' j, (i, j) ∈ S → (i'', j) ∈ S → d i ≤ d i' → d i' ≤ d i'' → (i', j) ∈ S)
    (F K : Type*) [Field F] [Field K] :
    (indicator F S).eRank = (indicator K S).eRank := by
  classical
  set T := hS.toFinset with hT
  set V : Finset ℝ := T.image fun p => d p.1 with hV
  let f : ℝ → ℕ := fun v => (V.filter (· < v)).card
  have hflt : ∀ v ∈ V, f v < V.card := fun v hv =>
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨v, hv, lt_irrefl _⟩)
  have hfmono : ∀ v ∈ V, ∀ w, v < w → f v < f w := fun v hv w hvw => by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨fun x hx => ?_, fun h => ?_⟩)
    · rw [Finset.mem_filter] at hx ⊢
      exact ⟨hx.1, hx.2.trans hvw⟩
    · have : v ∈ V.filter (· < w) := Finset.mem_filter.2 ⟨hv, hvw⟩
      rw [← h, Finset.mem_filter] at this
      exact lt_irrefl _ this.2
  have hfsurj : ∀ k < V.card, ∃ v ∈ V, f v = k := by
    have hinj : Set.InjOn f V := by
      intro v hv w hw h
      rcases lt_trichotomy v w with h1 | h1 | h1
      · exact absurd h (hfmono v hv w h1).ne
      · exact h1
      · exact absurd h (hfmono w hw v h1).ne'
    have h1 : V.image f = Finset.range V.card := by
      refine Finset.eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
        exact Finset.mem_range.2 (hflt v hv)
      · rw [Finset.card_image_of_injOn hinj, Finset.card_range]
    intro k hk
    have := Finset.mem_range.2 hk
    rw [← h1] at this
    exact Finset.mem_image.1 this
  let c : ℤ → ℕ := fun i => if d i ∈ V then f (d i) else V.card
  have hcV : ∀ {i}, d i ∈ V → c i = f (d i) := fun h => if_pos h
  have hrow : ∀ {i j}, (i, j) ∈ S → d i ∈ V := fun {i j} h =>
    Finset.mem_image.2 ⟨(i, j), hS.mem_toFinset.2 h, rfl⟩
  have hhit : ∀ k < V.card, ∃ i, c i = k := fun k hk => by
    obtain ⟨v, hv, rfl⟩ := hfsurj k hk
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hv
    exact ⟨p.1, hcV hv⟩
  -- every nonempty column is an interval of `c`
  have hcol : ∀ j, (∃ i, (i, j) ∈ S) → ∃ p : ℕ × ℕ, p.1 < p.2 ∧ p.2 ≤ V.card ∧
      ∀ i, (i, j) ∈ S ↔ p.1 ≤ c i ∧ c i < p.2 := by
    intro j hj
    have hfin : {i | (i, j) ∈ S}.Finite :=
      (hS.image Prod.fst).subset fun i hi => ⟨(i, j), hi, rfl⟩
    obtain ⟨i1, h1, hmin⟩ := Set.exists_min_image _ d hfin hj
    obtain ⟨i2, h2, hmax⟩ := Set.exists_max_image _ d hfin hj
    have hle : ∀ {i i'}, d i ∈ V → d i' ∈ V → (c i ≤ c i' ↔ d i ≤ d i') := by
      intro i i' h h'
      rw [hcV h, hcV h']
      constructor
      · intro h3; by_contra! h4; exact absurd (hfmono _ h' _ h4) (not_lt.2 h3)
      · intro h3
        rcases h3.eq_or_lt with h4 | h4
        · rw [h4]
        · exact (hfmono _ h _ h4).le
    refine ⟨(c i1, c i2 + 1), Nat.lt_succ_of_le ((hle (hrow h1) (hrow h2)).2 (hmin _ h2)), ?_, ?_⟩
    · rw [hcV (hrow h2)]; exact hflt _ (hrow h2)
    · intro i
      constructor
      · intro hi
        exact ⟨(hle (hrow h1) (hrow hi)).2 (hmin _ hi),
          Nat.lt_succ_of_le ((hle (hrow hi) (hrow h2)).2 (hmax _ hi))⟩
      · rintro ⟨h3, h4⟩
        have h5 : d i ∈ V := by
          by_contra h
          have h6 : c i = V.card := if_neg h
          have h7 := hflt _ (hrow h2)
          rw [← hcV (hrow h2)] at h7
          simp only at h4
          omega
        exact hd i1 i i2 j h1 h2 ((hle (hrow h1) h5).1 h3) ((hle h5 (hrow h2)).1 (Nat.lt_succ_iff.1 h4))
  choose! g hg1 hg2 hg3 using hcol
  set E : Finset (ℕ × ℕ) := T.image fun p => g p.2 with hE
  have hEmem : ∀ x ∈ E, ∃ j, (∃ i, (i, j) ∈ S) ∧ x = g j := fun x hx => by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hx
    exact ⟨p.2, ⟨p.1, hS.mem_toFinset.1 hp⟩, rfl⟩
  have hspan := span_col (L := F) hS hg3 hE
  have hspan' := span_col (L := K) hS hg3 hE
  have hfinF : Module.Finite F (Submodule.span F (Set.range (indicator F S).col)) := by
    rw [hspan]; exact Module.Finite.span_of_finite F ((E.finite_toSet).image _)
  have hfinK : Module.Finite K (Submodule.span K (Set.range (indicator K S).col)) := by
    rw [hspan']; exact Module.Finite.span_of_finite K ((E.finite_toSet).image _)
  rw [eRank_eq_finrank, eRank_eq_finrank, hspan, hspan',
    finrank_span_iv c F K _ E le_rfl]
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := hEmem x hx
    exact hg1 j hj
  · intro x hx k _ hk
    obtain ⟨j, hj, rfl⟩ := hEmem x hx
    exact hhit k (hk.trans_le (hg2 j hj))

/-! ### The outlines -/

variable {ρ a b : ℝ}

lemma exists_farther (x : ℤ) (a : ℝ) : ∃ y : ℤ, |y - x| = 1 ∧ |(y : ℝ) - a| = |(x : ℝ) - a| + 1 := by
  rcases le_total a x with h | h
  · refine ⟨x + 1, by simp, ?_⟩
    push_cast
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · refine ⟨x - 1, by simp, ?_⟩
    push_cast
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

lemma dist_le_add_one {x y : ℤ} (a : ℝ) (h : |y - x| ≤ 1) : |(y : ℝ) - a| ≤ |(x : ℝ) - a| + 1 := by
  have h1 : |(y : ℝ) - x| ≤ 1 := by exact_mod_cast h
  have := abs_sub_le (y : ℝ) x a
  linarith

lemma mem_inner8_iff {i j : ℤ} : (i, j) ∈ inner8 (support ρ a b) ↔
    |(i : ℝ) - a| ^ 2 + |(j : ℝ) - b| ^ 2 ≤ ρ ^ 2 ∧
      ρ ^ 2 < (|(i : ℝ) - a| + 1) ^ 2 + (|(j : ℝ) - b| + 1) ^ 2 := by
  constructor
  · rintro ⟨h, ⟨x, y⟩, hq, h1⟩
    refine ⟨mem_support_iff.1 h, ?_⟩
    rw [mem_support_iff, not_le] at hq
    have h2 := dist_le_add_one a ((le_max_left _ _).trans h1.le)
    have h3 := dist_le_add_one b ((le_max_right _ _).trans h1.le)
    simp only at h2 h3
    nlinarith [abs_nonneg ((x : ℝ) - a), abs_nonneg ((y : ℝ) - b)]
  · rintro ⟨h, h1⟩
    obtain ⟨x, hx, hx'⟩ := exists_farther i a
    obtain ⟨y, hy, hy'⟩ := exists_farther j b
    refine ⟨mem_support_iff.2 h, (x, y), ?_, by simp [hx, hy]⟩
    rw [mem_support_iff, not_le, hx', hy']
    exact h1

lemma mem_inner4_iff {i j : ℤ} : (i, j) ∈ inner4 (support ρ a b) ↔
    |(i : ℝ) - a| ^ 2 + |(j : ℝ) - b| ^ 2 ≤ ρ ^ 2 ∧
      (ρ ^ 2 < (|(i : ℝ) - a| + 1) ^ 2 + |(j : ℝ) - b| ^ 2 ∨
        ρ ^ 2 < |(i : ℝ) - a| ^ 2 + (|(j : ℝ) - b| + 1) ^ 2) := by
  constructor
  · rintro ⟨h, ⟨x, y⟩, hq, h1⟩
    refine ⟨mem_support_iff.1 h, ?_⟩
    rw [mem_support_iff, not_le] at hq
    simp only at h1
    have e1 := abs_nonneg (x - i)
    have e2 := abs_nonneg (y - j)
    rcases (show (|y - j| = 0 ∧ |x - i| ≤ 1) ∨ (|x - i| = 0 ∧ |y - j| ≤ 1) by omega) with h2 | h2
    · left
      have h3 : y = j := by have := abs_eq_zero.1 h2.1; omega
      have h4 := dist_le_add_one a h2.2
      subst h3
      nlinarith [abs_nonneg ((x : ℝ) - a)]
    · right
      have h3 : x = i := by have := abs_eq_zero.1 h2.1; omega
      have h4 := dist_le_add_one b h2.2
      subst h3
      nlinarith [abs_nonneg ((y : ℝ) - b)]
  · rintro ⟨h, h1 | h1⟩
    · obtain ⟨x, hx, hx'⟩ := exists_farther i a
      refine ⟨mem_support_iff.2 h, (x, j), ?_, by simp [hx]⟩
      rw [mem_support_iff, not_le, hx']
      exact h1
    · obtain ⟨y, hy, hy'⟩ := exists_farther j b
      refine ⟨mem_support_iff.2 h, (i, y), ?_, by simp [hy]⟩
      rw [mem_support_iff, not_le, hy']
      exact h1

/-- The indicator rank of the 4-boundary of a disk, of its 8-boundary, and of the unit-width closed
annulus is the same over every field, at every centre and every real radius. -/
theorem outline_eRank_field_independent (F K : Type*) [Field F] [Field K] (ρ a b : ℝ) :
    (indicator F (inner4 (support ρ a b))).eRank = (indicator K (inner4 (support ρ a b))).eRank ∧
    (indicator F (inner8 (support ρ a b))).eRank = (indicator K (inner8 (support ρ a b))).eRank ∧
    (indicator F (unitAnnulus ρ a b)).eRank = (indicator K (unitAnnulus ρ a b)).eRank := by
  have hfin := finite_support ρ a b
  refine ⟨eRank_indicator_of_interval (hfin.subset fun _ h => h.1) (fun i => |(i : ℝ) - a|) ?_ F K,
    eRank_indicator_of_interval (hfin.subset fun _ h => h.1) (fun i => |(i : ℝ) - a|) ?_ F K,
    eRank_indicator_of_interval (finite_unitAnnulus ρ a b) (fun i => |(i : ℝ) - a|) ?_ F K⟩
  · intro i i' i'' j h h'' h1 h2
    rw [mem_inner4_iff] at *
    have e := abs_nonneg ((i : ℝ) - a)
    refine ⟨by nlinarith [h''.1], h.2.imp (fun h3 => ?_) fun h3 => ?_⟩ <;> nlinarith
  · intro i i' i'' j h h'' h1 h2
    rw [mem_inner8_iff] at *
    have e := abs_nonneg ((i : ℝ) - a)
    exact ⟨by nlinarith [h''.1], by nlinarith [h.2]⟩
  · intro i i' i'' j h h'' h1 h2
    have e := abs_nonneg ((i : ℝ) - a)
    simp only [unitAnnulus, Set.mem_ofPred_eq] at *
    rw [← sq_abs ((_ : ℝ) - a)] at *
    constructor <;> nlinarith [h.1, h''.2, abs_nonneg ((i' : ℝ) - a)]

end LatticeDisk
