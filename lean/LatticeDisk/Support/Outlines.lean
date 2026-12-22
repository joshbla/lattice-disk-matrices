import LatticeDisk.Support.DiskTermRank

/-!
# Structural deficiency of digital outlines (`thm:outlines`)
-/

open Matrix

namespace LatticeDisk

variable {R : ℕ} {a b : ℝ}

/-- `inner4`: the points of `S` with a 4-neighbour outside `S`. -/
def inner4 (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p | p ∈ S ∧ ∃ q, q ∉ S ∧ |q.1 - p.1| + |q.2 - p.2| = 1}

/-- `inner8`: the points of `S` with an 8-neighbour outside `S`. -/
def inner8 (S : Set (ℤ × ℤ)) : Set (ℤ × ℤ) :=
  {p | p ∈ S ∧ ∃ q, q ∉ S ∧ max |q.1 - p.1| |q.2 - p.2| = 1}

/-- The unit-width closed annulus `(R - 1/2)² ≤ (i - a)² + (j - b)² ≤ (R + 1/2)²`. -/
def unitAnnulus (R a b : ℝ) : Set (ℤ × ℤ) :=
  {p | (R - 1 / 2) ^ 2 ≤ ((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2 ∧
    ((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2 ≤ (R + 1 / 2) ^ 2}

lemma inner4_subset_inner8 (S : Set (ℤ × ℤ)) : inner4 S ⊆ inner8 S := by
  rintro p ⟨hp, q, hq, h⟩
  refine ⟨hp, q, hq, ?_⟩
  have := abs_nonneg (q.1 - p.1)
  have := abs_nonneg (q.2 - p.2)
  omega

lemma inner8_subset (S : Set (ℤ × ℤ)) : inner8 S ⊆ S := fun _ h => h.1

lemma finite_unitAnnulus (R a b : ℝ) : (unitAnnulus R a b).Finite :=
  (finite_support (R + 1 / 2) a b).subset fun _ h => h.2

/-- Points of the 8-boundary have a coordinate offset above `R / √2 - 1`. -/
lemma inner8_offset {p : ℤ × ℤ} (hp : p ∈ inner8 (support R a b)) :
    R / Real.sqrt 2 - 1 < |(p.1 : ℝ) - a| ∨ R / Real.sqrt 2 - 1 < |(p.2 : ℝ) - b| := by
  obtain ⟨-, q, hq, h⟩ := hp
  by_contra! hc
  apply hq
  have h1 : |(q.1 : ℝ) - p.1| ≤ 1 := by exact_mod_cast h ▸ le_max_left _ _
  have h2 : |(q.2 : ℝ) - p.2| ≤ 1 := by exact_mod_cast h ▸ le_max_right _ _
  have h3 : |(q.1 : ℝ) - a| ≤ R / Real.sqrt 2 := by
    have := abs_sub_le (q.1 : ℝ) p.1 a
    linarith [hc.1]
  have h4 : |(q.2 : ℝ) - b| ≤ R / Real.sqrt 2 := by
    have := abs_sub_le (q.2 : ℝ) p.2 b
    linarith [hc.2]
  have h5 : (R / Real.sqrt 2) ^ 2 = (R : ℝ) ^ 2 / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
  have h6 := pow_le_pow_left₀ (abs_nonneg _) h3 2
  have h7 := pow_le_pow_left₀ (abs_nonneg _) h4 2
  rw [sq_abs, h5] at h6 h7
  show ((q.1 : ℝ) - a) ^ 2 + ((q.2 : ℝ) - b) ^ 2 ≤ (R : ℝ) ^ 2
  linarith

lemma offsets_le {ρ : ℝ} (hρ : 0 ≤ ρ) {i j : ℤ} (h : (i, j) ∈ support ρ a b) :
    |(i : ℝ) - a| ≤ ρ ∧ |(j : ℝ) - b| ≤ ρ := by
  have h : ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 ≤ ρ ^ 2 := h
  exact ⟨abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((j : ℝ) - b)]) hρ,
    abs_le_of_sq_le_sq (by nlinarith [sq_nonneg ((i : ℝ) - a)]) hρ⟩

lemma card_Icc_ceil_floor_le {x y : ℝ} (h : x ≤ y + 1) :
    ((Finset.Icc ⌈x⌉ ⌊y⌋).card : ℝ) ≤ y - x + 1 := by
  rw [Int.card_Icc]
  have h1 := Int.floor_le y
  have h2 := Int.le_ceil x
  rcases le_total 0 (⌊y⌋ + 1 - ⌈x⌉) with h3 | h3
  · have : (((⌊y⌋ + 1 - ⌈x⌉).toNat : ℤ) : ℝ) = ((⌊y⌋ + 1 - ⌈x⌉ : ℤ) : ℝ) := by
      rw [Int.toNat_of_nonneg h3]
    rw [Int.cast_natCast] at this
    rw [this]; push_cast; linarith
  · rw [Int.toNat_of_nonpos h3]; push_cast; linarith

/-- The lines at offset between `α` and `β` from `a`. -/
lemma exists_lines (a : ℝ) {α β : ℝ} (h : α ≤ β + 1) : ∃ I : Finset ℤ,
    (∀ i : ℤ, α ≤ |(i : ℝ) - a| → |(i : ℝ) - a| ≤ β → i ∈ I) ∧
    (I.card : ℝ) ≤ 2 * (β - α + 1) := by
  classical
  refine ⟨Finset.Icc ⌈a + α⌉ ⌊a + β⌋ ∪ Finset.Icc ⌈a - β⌉ ⌊a - α⌋, fun i h1 h2 => ?_, ?_⟩
  · rw [Finset.mem_union, Finset.mem_Icc, Finset.mem_Icc, Int.ceil_le, Int.le_floor, Int.ceil_le,
      Int.le_floor]
    rcases abs_cases ((i : ℝ) - a) with ⟨h3, -⟩ | ⟨h3, -⟩ <;> rw [h3] at h1 h2
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · have h1 := card_Icc_ceil_floor_le (x := a + α) (y := a + β) (by linarith)
    have h2 := card_Icc_ceil_floor_le (x := a - β) (y := a - α) (by linarith)
    have h3 : ((Finset.Icc ⌈a + α⌉ ⌊a + β⌋ ∪ Finset.Icc ⌈a - β⌉ ⌊a - α⌋).card : ℝ) ≤
        (Finset.Icc ⌈a + α⌉ ⌊a + β⌋).card + (Finset.Icc ⌈a - β⌉ ⌊a - α⌋).card := by
      exact_mod_cast Finset.card_union_le _ _
    linarith

/-- A pattern whose points all have a coordinate offset at least `α`, and both at most `β`, has
term rank at most `4 (β - α + 1)`. -/
lemma termRank_le_of_offsets {S : Set (ℤ × ℤ)} {α β : ℝ} (hαβ : α ≤ β + 1)
    (h1 : ∀ i j, (i, j) ∈ S → α ≤ |(i : ℝ) - a| ∨ α ≤ |(j : ℝ) - b|)
    (h2 : ∀ i j, (i, j) ∈ S → |(i : ℝ) - a| ≤ β ∧ |(j : ℝ) - b| ≤ β) :
    (termRank S : ℝ) ≤ 4 * (β - α + 1) := by
  obtain ⟨I, hI, hI'⟩ := exists_lines a hαβ
  obtain ⟨J, hJ, hJ'⟩ := exists_lines b hαβ
  have := termRank_le_of_cover (S := S) I J fun i j hij =>
    (h1 i j hij).imp (fun h => hI i h (h2 i j hij).1) (fun h => hJ j h (h2 i j hij).2)
  have : (termRank S : ℝ) ≤ I.card + J.card := by exact_mod_cast this
  linarith

/-- `thm:outlines`(b), with constant `8` valid for every radius and centre. -/
theorem outlines_le (R : ℕ) (hR : 1 ≤ R) (a b : ℝ) :
    (termRank (inner4 (support R a b)) : ℝ) ≤ (4 - 2 * Real.sqrt 2) * R + 8 ∧
    (termRank (inner8 (support R a b)) : ℝ) ≤ (4 - 2 * Real.sqrt 2) * R + 8 ∧
    (termRank (unitAnnulus R a b) : ℝ) ≤ (4 - 2 * Real.sqrt 2) * R + 8 := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : (1.4 : ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
  have hdiv : ∀ x : ℝ, x / Real.sqrt 2 = x * Real.sqrt 2 / 2 := by
    intro x; rw [div_eq_div_iff hs.ne' (by norm_num)]; linear_combination x * hs2.symm
  have h8 : (termRank (inner8 (support R a b)) : ℝ) ≤ (4 - 2 * Real.sqrt 2) * R + 8 := by
    have := termRank_le_of_offsets (a := a) (b := b) (S := inner8 (support R a b))
      (α := R / Real.sqrt 2 - 1) (β := R) (by rw [hdiv]; nlinarith)
      (fun i j h => (inner8_offset h).imp le_of_lt le_of_lt)
      (fun i j h => offsets_le (by positivity) h.1)
    rw [hdiv] at this
    linarith
  refine ⟨?_, h8, ?_⟩
  · refine le_trans ?_ h8
    exact_mod_cast termRank_mono ((finite_support _ _ _).subset (inner8_subset _))
      (inner4_subset_inner8 _)
  · have := termRank_le_of_offsets (a := a) (b := b) (S := unitAnnulus R a b)
      (α := (R - 1 / 2) / Real.sqrt 2) (β := R + 1 / 2) (by rw [hdiv]; nlinarith)
      (fun i j h => ?_) (fun i j h => offsets_le (by positivity) h.2)
    · rw [hdiv] at this
      nlinarith
    · by_contra! hc
      have h1 : ((R : ℝ) - 1 / 2) ^ 2 ≤ ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 := h.1
      have h2 := pow_lt_pow_left₀ hc.1 (abs_nonneg _) (n := 2) (by norm_num)
      have h3 := pow_lt_pow_left₀ hc.2 (abs_nonneg _) (n := 2) (by norm_num)
      rw [sq_abs, div_pow, Real.sq_sqrt (by norm_num)] at h2 h3
      linarith

/-! ### The centred outlines -/

/-- `s = ⌊R / √2⌋`. -/
noncomputable def diagIndex (R : ℕ) : ℕ := ⌊(R : ℝ) / Real.sqrt 2⌋₊

lemma diagIndex_spec (R : ℕ) : (diagIndex R : ℝ) ≤ R / Real.sqrt 2 ∧
    (R : ℝ) / Real.sqrt 2 < diagIndex R + 1 ∧ 2 * (diagIndex R) ^ 2 ≤ R ^ 2 ∧
    R ^ 2 < 2 * (diagIndex R + 1) ^ 2 := by
  have h1 : (diagIndex R : ℝ) ≤ R / Real.sqrt 2 := Nat.floor_le (by positivity)
  have h2 : (R : ℝ) / Real.sqrt 2 < diagIndex R + 1 := Nat.lt_floor_add_one _
  have h3 := pow_le_pow_left₀ (by positivity) h1 2
  have h4 := pow_lt_pow_left₀ h2 (by positivity) (n := 2) (by norm_num)
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h3 h4
  refine ⟨h1, h2, ?_, ?_⟩
  · have : 2 * (diagIndex R : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by linarith
    exact_mod_cast this
  · have : (R : ℝ) ^ 2 < 2 * ((diagIndex R : ℝ) + 1) ^ 2 := by linarith
    exact_mod_cast this

lemma mem_support_zero {i j : ℤ} : (i, j) ∈ support R 0 0 ↔ i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 := by
  rw [← @Int.cast_le ℝ]; simp [support]

/-- `h_i = ⌊√(R² - i²)⌋`. -/
def height (R : ℕ) (i : ℤ) : ℤ := Int.sqrt ((R : ℤ) ^ 2 - i ^ 2)

lemma height_spec {i : ℤ} (h1 : (diagIndex R : ℤ) < i) (h2 : i < R) :
    1 ≤ height R i ∧ height R i ≤ diagIndex R ∧ i ^ 2 + height R i ^ 2 ≤ (R : ℤ) ^ 2 ∧
    (R : ℤ) ^ 2 < i ^ 2 + (height R i + 1) ^ 2 := by
  have h0 : 0 ≤ (R : ℤ) ^ 2 - i ^ 2 := by nlinarith
  obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le h0
  have hh : height R i = (Nat.sqrt m : ℤ) := by rw [height, hm]; rfl
  have h3 : (Nat.sqrt m : ℤ) * Nat.sqrt m ≤ m := by exact_mod_cast Nat.sqrt_le m
  have h4 : (m : ℤ) < (Nat.sqrt m + 1) * (Nat.sqrt m + 1) := by exact_mod_cast Nat.lt_succ_sqrt m
  have h5 : (0 : ℤ) ≤ Nat.sqrt m := by positivity
  have h6 : (R : ℤ) ^ 2 < 2 * ((diagIndex R : ℤ) + 1) ^ 2 := by exact_mod_cast (diagIndex_spec R).2.2.2
  rw [hh]
  refine ⟨?_, ?_, by nlinarith, by nlinarith⟩
  · by_contra! h
    have : (Nat.sqrt m : ℤ) = 0 := by omega
    rw [this] at h4
    nlinarith
  · by_contra! h
    nlinarith

lemma height_strictAnti {i j : ℤ} (h1 : (diagIndex R : ℤ) < i) (h2 : i < j) (h3 : j < R) :
    height R j < height R i := by
  obtain ⟨-, a2, -, a4⟩ := height_spec h1 (h2.trans h3)
  obtain ⟨b1, -, b3, -⟩ := height_spec (h1.trans h2) h3
  obtain ⟨a1, -⟩ := height_spec h1 (h2.trans h3)
  by_contra! h
  nlinarith

lemma diagIndex_lt (hR : 1 ≤ R) : diagIndex R < R := by
  have := (diagIndex_spec R).2.2.1
  by_contra! h
  nlinarith

lemma sign_mem_inner4 {i j : ℤ} (hi : 0 ≤ i) (hj : 0 ≤ j) (h : i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2)
    (h' : (R : ℤ) ^ 2 < i ^ 2 + (j + 1) ^ 2) {e : ℤ} (he : e = 1 ∨ e = -1) :
    (e * i, e * j) ∈ inner4 (support R 0 0) ∧ (e * j, e * i) ∈ inner4 (support R 0 0) := by
  have he2 : e ^ 2 = 1 := by rcases he with rfl | rfl <;> norm_num
  have hea : |e| = 1 := by rcases he with rfl | rfl <;> norm_num
  refine ⟨⟨mem_support_zero.2 ?_, (e * i, e * (j + 1)), ?_, ?_⟩,
    ⟨mem_support_zero.2 ?_, (e * (j + 1), e * i), ?_, ?_⟩⟩
  · rw [mul_pow, mul_pow, he2]; linarith
  · rw [mem_support_zero, mul_pow, mul_pow, he2]; linarith
  · simp only [sub_self, abs_zero, zero_add]
    rw [show e * (j + 1) - e * j = e by ring, hea]
  · rw [mul_pow, mul_pow, he2]; linarith
  · rw [mem_support_zero, mul_pow, mul_pow, he2]; linarith
  · simp only [sub_self, abs_zero, add_zero]
    rw [show e * (j + 1) - e * j = e by ring, hea]

lemma le_termRank_inner4 (hR : 1 ≤ R) :
    4 * ((R : ℤ) - diagIndex R) - 2 ≤ termRank (inner4 (support R 0 0)) := by
  classical
  have hs := diagIndex_lt hR
  let sg : Bool → ℤ := fun e => if e then 1 else -1
  have hsg : ∀ e, sg e = 1 ∨ sg e = -1 := fun e => by cases e <;> simp [sg]
  let K : Finset ((Bool × Bool × ℤ) ⊕ Bool) :=
    (Finset.univ ×ˢ Finset.univ ×ˢ Finset.Ioo (diagIndex R : ℤ) R).disjSum Finset.univ
  let f : (Bool × Bool × ℤ) ⊕ Bool → ℤ := Sum.elim
    (fun x => sg x.1 * if x.2.1 then x.2.2 else height R x.2.2) (fun t => if t then (R : ℤ) else 0)
  let g : (Bool × Bool × ℤ) ⊕ Bool → ℤ := Sum.elim
    (fun x => sg x.1 * if x.2.1 then height R x.2.2 else x.2.2) (fun t => if t then 0 else (R : ℤ))
  have hK : ∀ (e t : Bool) (i : ℤ), Sum.inl (e, t, i) ∈ K → (diagIndex R : ℤ) < i ∧ i < R := by
    intro e t i h
    simpa [K] using h
  have hinj : ∀ i j : ℤ, (diagIndex R : ℤ) < i ∧ i < R → (diagIndex R : ℤ) < j ∧ j < R →
      height R i = height R j → i = j := by
    intro i j hi hj h
    rcases lt_trichotomy i j with h1 | h1 | h1
    · exact absurd h (height_strictAnti hi.1 h1 hj.2).ne'
    · exact h1
    · exact absurd h (height_strictAnti hj.1 h1 hi.2).ne
  have hcard : (K.card : ℤ) = 4 * ((R : ℤ) - diagIndex R) - 2 := by
    simp only [K, Finset.card_disjSum, Finset.card_product, Finset.card_univ, Fintype.card_bool,
      Int.card_Ioo]
    omega
  rw [← hcard]
  have hf : Set.InjOn f K := by
    rintro (⟨e, t, i⟩ | t) hx (⟨e', t', i'⟩ | t') hy h
    · have hi := hK _ _ _ hx
      have hi' := hK _ _ _ hy
      have a1 := height_spec hi.1 hi.2
      have a2 := height_spec hi'.1 hi'.2
      have a3 := hinj i i' hi hi'
      cases e <;> cases t <;> cases e' <;> cases t' <;>
        simp [f, sg] at h <;> first | (exfalso; omega) | (have := a3 (by omega); simp [this]) |
          (have : i = i' := by omega
           simp [this])
    · have hi := hK _ _ _ hx
      have a1 := height_spec hi.1 hi.2
      cases e <;> cases t <;> cases t' <;> simp [f, sg] at h <;> exfalso <;> omega
    · have hi := hK _ _ _ hy
      have a1 := height_spec hi.1 hi.2
      cases e' <;> cases t <;> cases t' <;> simp [f, sg] at h <;> exfalso <;> omega
    · cases t <;> cases t' <;> simp [f] at h ⊢ <;> omega
  have hg : Set.InjOn g K := by
    rintro (⟨e, t, i⟩ | t) hx (⟨e', t', i'⟩ | t') hy h
    · have hi := hK _ _ _ hx
      have hi' := hK _ _ _ hy
      have a1 := height_spec hi.1 hi.2
      have a2 := height_spec hi'.1 hi'.2
      have a3 := hinj i i' hi hi'
      cases e <;> cases t <;> cases e' <;> cases t' <;>
        simp [g, sg] at h <;> first | (exfalso; omega) | (have := a3 (by omega); simp [this]) |
          (have : i = i' := by omega
           simp [this])
    · have hi := hK _ _ _ hx
      have a1 := height_spec hi.1 hi.2
      cases e <;> cases t <;> cases t' <;> simp [g, sg] at h <;> exfalso <;> omega
    · have hi := hK _ _ _ hy
      have a1 := height_spec hi.1 hi.2
      cases e' <;> cases t <;> cases t' <;> simp [g, sg] at h <;> exfalso <;> omega
    · cases t <;> cases t' <;> simp [g] at h ⊢ <;> omega
  have := le_termRank_of_injOn (((finite_support R 0 0).subset (inner8_subset _)).subset
    (inner4_subset_inner8 _)) K f g hf hg ?_
  · exact_mod_cast this
  · rintro (⟨e, t, i⟩ | t) hx
    · have hi := hK _ _ _ hx
      obtain ⟨a1, -, a3, a4⟩ := height_spec hi.1 hi.2
      have := sign_mem_inner4 (R := R) (by omega : 0 ≤ i) (by omega) a3 a4 (hsg e)
      cases t
      · exact this.2
      · exact this.1
    · have := sign_mem_inner4 (R := R) (i := R) (j := 0) (by omega) le_rfl (by simp)
        (by nlinarith) (Or.inl rfl)
      simp only [one_mul] at this
      cases t
      · exact this.2
      · exact this.1

lemma termRank_inner8_le (hR : 1 ≤ R) :
    (termRank (inner8 (support R 0 0)) : ℤ) ≤ 4 * ((R : ℤ) - diagIndex R) + 2 := by
  classical
  have hs := diagIndex_lt hR
  let I : Finset ℤ := insert 0 (Finset.Icc (diagIndex R : ℤ) (R - 1) ∪
    Finset.Icc (-((R : ℤ) - 1)) (-(diagIndex R : ℤ)))
  have hI : I.card ≤ 2 * (R - diagIndex R) + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    have := Finset.card_union_le (Finset.Icc (diagIndex R : ℤ) (R - 1))
      (Finset.Icc (-((R : ℤ) - 1)) (-(diagIndex R : ℤ)))
    rw [Int.card_Icc, Int.card_Icc] at this
    omega
  have key : ∀ i j : ℤ, i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 →
      R / Real.sqrt 2 - 1 < |(i : ℝ) - 0| → i ∈ I ∨ j = 0 := by
    intro i j hij hi
    have h1 : ((diagIndex R : ℤ) : ℝ) - 1 < ((|i| : ℤ) : ℝ) := by
      rw [sub_zero] at hi
      push_cast
      linarith [(diagIndex_spec R).1]
    have h2 : (diagIndex R : ℤ) - 1 < |i| := by exact_mod_cast h1
    have h3 := abs_le.1 (abs_le_of_sq_le_sq (a := i) (b := R)
      (by nlinarith [sq_nonneg j]) (by positivity))
    by_cases hj : j = 0
    · exact Or.inr hj
    · left
      have h4 : 0 < j ^ 2 := by positivity
      have h5 : i ≠ R := by rintro rfl; linarith
      have h6 : i ≠ -R := by rintro rfl; nlinarith
      simp only [I, Finset.mem_insert, Finset.mem_union, Finset.mem_Icc]
      right
      rcases abs_cases i with ⟨h7, -⟩ | ⟨h7, -⟩ <;> rw [h7] at h2 <;> omega
  have := termRank_le_of_cover (S := inner8 (support R 0 0)) I I fun i j hij => by
    have h0 : (0 : ℤ) ∈ I := Finset.mem_insert_self _ _
    have h1 := mem_support_zero.1 hij.1
    rcases inner8_offset hij with h | h
    · rcases key i j h1 h with h | rfl
      exacts [Or.inl h, Or.inr h0]
    · rcases key j i (by linarith) h with h | rfl
      exacts [Or.inr h, Or.inl h0]
  omega

/-- A pattern inside the centred disk, on the canvas `[-R, R]²`. -/
def onCanvas (R : ℕ) (S : Set (ℤ × ℤ)) :
    Set (Finset.Icc (-(R : ℤ)) R × Finset.Icc (-(R : ℤ)) R) :=
  {p | (p.1.1, p.2.1) ∈ S}

lemma onCanvas_singular (hR : 1 ≤ R) {S : Set (ℤ × ℤ)} (hS : S ⊆ support R 0 0) {F : Type*}
    [Field F] {A : Matrix (Finset.Icc (-(R : ℤ)) R) (Finset.Icc (-(R : ℤ)) R) F}
    (hA : IsFilling (onCanvas R S) A) : ¬ IsUnit A := by
  refine not_isUnit_of_termRank_lt ?_ hA
  have h1 : termRank (onCanvas R S) ≤ termRank (support R 0 0) := by
    rw [← termRank_image (Set.toFinite _) Subtype.val_injective Subtype.val_injective]
    refine termRank_mono (finite_support _ _ _) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hS hp
  rw [(termRank_disk_zero hR).2.2] at h1
  rw [Fintype.card_coe, Int.card_Icc]
  omega

/-- `thm:outlines`(a), for the centred 4-boundary and 8-boundary: the bounds on the term rank, the
form `(4 - 2√2) R + O(1)` with constant `6`, and the structural deficiency. -/
theorem centred_outlines (hR : 1 ≤ R) (S : Set (ℤ × ℤ))
    (hS : S = inner4 (support R 0 0) ∨ S = inner8 (support R 0 0)) :
    (4 * ((R : ℤ) - diagIndex R) - 2 ≤ termRank S ∧
      (termRank S : ℤ) ≤ 4 * ((R : ℤ) - diagIndex R) + 2) ∧
    |(termRank S : ℝ) - (4 - 2 * Real.sqrt 2) * R| ≤ 6 ∧
    4 * (diagIndex R : ℤ) - 2 * R - 1 ≤ (2 * R + 1) - termRank S ∧
    (2 * Real.sqrt 2 - 2) * R - 5 < ((4 * (diagIndex R : ℤ) - 2 * R - 1 : ℤ) : ℝ) ∧
    ∀ (F : Type*) [Field F] (A : Matrix (Finset.Icc (-(R : ℤ)) R) (Finset.Icc (-(R : ℤ)) R) F),
      IsFilling (onCanvas R S) A → ¬ IsUnit A := by
  have h48 := termRank_mono ((finite_support R 0 0).subset (inner8_subset _))
      (inner4_subset_inner8 (support R 0 0))
  have h1 := le_termRank_inner4 hR
  have h2 := termRank_inner8_le hR
  have hb : 4 * ((R : ℤ) - diagIndex R) - 2 ≤ termRank S ∧
      (termRank S : ℤ) ≤ 4 * ((R : ℤ) - diagIndex R) + 2 := by
    rcases hS with rfl | rfl <;> constructor <;> omega
  have hsub : S ⊆ support R 0 0 := by
    rcases hS with rfl | rfl
    exacts [(inner4_subset_inner8 _).trans (inner8_subset _), inner8_subset _]
  obtain ⟨s1, s2, -, -⟩ := diagIndex_spec R
  have hdiv : (R : ℝ) / Real.sqrt 2 = R * Real.sqrt 2 / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num), mul_assoc, Real.mul_self_sqrt (by norm_num)]
  rw [hdiv] at s1 s2
  have b1 : 4 * ((R : ℝ) - diagIndex R) - 2 ≤ termRank S := by exact_mod_cast hb.1
  have b2 : (termRank S : ℝ) ≤ 4 * ((R : ℝ) - diagIndex R) + 2 := by exact_mod_cast hb.2
  refine ⟨hb, ?_, by omega, ?_, fun F _ A hA => onCanvas_singular hR hsub hA⟩
  · rw [abs_le]; constructor <;> linarith
  · push_cast; linarith

end LatticeDisk
