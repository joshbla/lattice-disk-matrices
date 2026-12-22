import LatticeDisk.Symmetry
import LatticeDisk.Extremes.SpecialCentres

/-!
# Sorted folded distances and the quarter-shift maximum (`thm:max`)

Provides the reusable sorted-distance description for centres `(a, b) ∈ [0, 1/2]²`
(used both in `thm:max` and in Section 3's maximising-set results) and proves `thm:max`:
for every integer `R ≥ 1` and every field `F`,
`max_{(a, b) ∈ ℝ²} rank_F D_R(a, b) = rank_F D_R(1/4, 1/4) = 4R - ⌊√8 R⌋`.
-/

namespace LatticeDisk

section SortedDistances

/-- The `i`-th sorted folded distance for `a ∈ [0, 1/2]`:
`x_i = i/2 + 1/4 + (-1)^i (a - 1/4)`. -/
noncomputable def sortedDist (a : ℝ) (i : ℕ) : ℝ :=
  (i : ℝ) / 2 + 1 / 4 + (-1 : ℝ) ^ i * (a - 1 / 4)

/-- The lattice index achieving `sortedDist a i`: `0, 1, -1, 2, -2, ...`. -/
def sortedIndex (i : ℕ) : ℤ :=
  if i % 2 = 0 then -((i / 2 : ℕ) : ℤ) else ((i / 2 : ℕ) : ℤ) + 1

lemma sortedDist_even (a : ℝ) (k : ℕ) : sortedDist a (2 * k) = (k : ℝ) + a := by
  simp only [sortedDist, pow_mul, neg_one_sq, one_pow, one_mul]
  push_cast
  ring

lemma sortedDist_odd (a : ℝ) (k : ℕ) : sortedDist a (2 * k + 1) = (k : ℝ) + 1 - a := by
  simp only [sortedDist, pow_add, pow_mul, neg_one_sq, one_pow, pow_one]
  push_cast
  ring

lemma abs_sortedIndex_sub_eq_sortedDist {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : ℕ) :
    |(sortedIndex i : ℝ) - a| = sortedDist a i := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, sortedDist_even]
    simp only [sortedIndex, Nat.mul_mod_right, ↓reduceIte,
      Nat.mul_div_cancel_left k (by norm_num : 0 < 2), Int.cast_neg, Int.cast_natCast]
    rw [abs_of_nonpos (by linarith [ha.1, Nat.cast_nonneg (α := ℝ) k])]
    ring
  · rw [sortedDist_odd]
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hdiv : (2 * k + 1) / 2 = k := by omega
    simp only [sortedIndex, hmod, ↓reduceIte, hdiv, Int.cast_add, Int.cast_natCast, Int.cast_one]
    rw [abs_of_nonneg (by linarith [ha.2, Nat.cast_nonneg (α := ℝ) k])]

lemma sortedDist_mem_folded {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : ℕ) :
    sortedDist a i ∈ folded a :=
  ⟨sortedIndex i, abs_sortedIndex_sub_eq_sortedDist ha i⟩

lemma sortedDist_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : ℕ) :
    0 ≤ sortedDist a i :=
  folded_nonneg (sortedDist_mem_folded ha i)

lemma sortedDist_succ_sub (a : ℝ) (i : ℕ) :
    sortedDist a (i + 1) - sortedDist a i = if i % 2 = 0 then 1 - 2 * a else 2 * a := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have h2k : k + k = 2 * k := by omega
    rw [h2k, sortedDist_odd, sortedDist_even]
    simp only [Nat.mul_mod_right, ↓reduceIte]
    ring
  · have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    have hsucc : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
    rw [hsucc, sortedDist_even, sortedDist_odd]
    simp only [hmod, ↓reduceIte]
    push_cast
    ring

lemma sortedDist_monotone {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Monotone (sortedDist a) := by
  refine monotone_nat_of_le_succ fun i => ?_
  have h := sortedDist_succ_sub a i
  split_ifs at h <;> linarith [ha.1, ha.2]

lemma sortedDist_strictMono {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) (1 / 2)) :
    StrictMono (sortedDist a) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  have h := sortedDist_succ_sub a i
  split_ifs at h <;> linarith [ha.1, ha.2]

lemma sortedIndex_injective : Function.Injective sortedIndex := by
  intro i j h
  simp only [sortedIndex] at h
  split_ifs at h with hi hj <;> omega

lemma sortedIndex_mem_Icc {R i : ℕ} (hi : i < 2 * R) :
    -(R : ℤ) + 1 ≤ sortedIndex i ∧ sortedIndex i ≤ (R : ℤ) := by
  simp only [sortedIndex]
  split_ifs <;> omega

/-- For `a ∈ [0, 1/2]` and integer `R ≥ 1`, every folded distance `x ∈ X_a` with `x ≤ R`
appears among `sortedDist a i` for `i < 2 * R`. -/
lemma exists_sortedDist_eq_of_le {R : ℕ} (hR : 1 ≤ R) {a x : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hx : x ∈ folded a) (hxR : x ≤ (R : ℝ)) :
    ∃ i < 2 * R, sortedDist a i = x := by
  obtain ⟨z, rfl⟩ := hx
  by_cases hz : 1 ≤ z
  · set k : ℕ := (z - 1).toNat
    have hk : (k : ℝ) = (z : ℝ) - 1 := by
      have : 0 ≤ z - 1 := by omega
      exact_mod_cast Int.toNat_of_nonneg this
    have hz1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    have habs : |(z : ℝ) - a| = (k : ℝ) + 1 - a := by
      rw [abs_of_nonneg (by linarith [ha.2]), hk]; ring
    have hk_lt : k < R := by
      by_contra! hge
      have hge' : (R : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
      linarith [ha.2]
    exact ⟨2 * k + 1, by omega, by dsimp only; rw [sortedDist_odd, habs]⟩
  · set k : ℕ := (-z).toNat
    have hk : (k : ℝ) = -(z : ℝ) := by
      have : 0 ≤ -z := by omega
      exact_mod_cast Int.toNat_of_nonneg this
    have hz0 : (z : ℝ) ≤ 0 := by exact_mod_cast (show z ≤ 0 by omega)
    have habs : |(z : ℝ) - a| = (k : ℝ) + a := by
      rw [abs_of_nonpos (by linarith [ha.1]), hk]; ring
    by_cases hkR : k < R
    · exact ⟨2 * k, by omega, by dsimp only; rw [sortedDist_even, habs]⟩
    · -- Only possible when `k = R` and `a = 0`, in which case `x = R = sortedDist 0 (2*R - 1)`
      have hge' : (R : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show R ≤ k by omega)
      have ha0 : a = 0 := by linarith [ha.1]
      have hk_eq : k = R := by
        have : (k : ℝ) ≤ (R : ℝ) := by linarith [ha.1]
        exact le_antisymm (by exact_mod_cast this) (by omega)
      refine ⟨2 * R - 1, by omega, ?_⟩
      have h2R : 2 * R - 1 = 2 * (R - 1) + 1 := by omega
      dsimp only
      rw [h2R, sortedDist_odd, habs, ha0, hk_eq]
      have hcast : ((R - 1 : ℕ) : ℝ) = (R : ℝ) - 1 := by rw [Nat.cast_sub hR]; simp
      rw [hcast]; ring

/-- Last occupied sorted column index `c_i ∈ {-1, 0, ..., 2R - 1}` in sorted row `i`,
as used in Section 3 (`lem:deficit`). -/
noncomputable def sortedColHeight (R : ℕ) (a b : ℝ) (i : ℕ) : ℤ := by
  classical
  let S := (Finset.range (2 * R)).filter fun j =>
    (sortedDist a i) ^ 2 + (sortedDist b j) ^ 2 ≤ (R : ℝ) ^ 2
  exact if hS : S.Nonempty then (S.max' hS : ℤ) else -1

/-- Last occupied sorted row index `r_j ∈ {-1, 0, ..., 2R - 1}` in sorted column `j`. -/
noncomputable def sortedRowHeight (R : ℕ) (a b : ℝ) (j : ℕ) : ℤ :=
  sortedColHeight R b a j

lemma sortedColHeight_ge_neg_one (R : ℕ) (a b : ℝ) (i : ℕ) :
    -1 ≤ sortedColHeight R a b i := by
  classical
  simp only [sortedColHeight]
  split_ifs <;> omega

lemma sortedColHeight_lt {R : ℕ} (hR : 1 ≤ R) (a b : ℝ) (i : ℕ) :
    sortedColHeight R a b i < 2 * (R : ℤ) := by
  classical
  simp only [sortedColHeight]
  split_ifs with hS
  · have hm := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.max'_mem _ hS)).1
    exact_mod_cast hm
  · omega

lemma le_sortedColHeight_iff {R i j : ℕ} {a b : ℝ}
    (_ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hj : j < 2 * R) :
    (j : ℤ) ≤ sortedColHeight R a b i ↔
      (sortedDist a i) ^ 2 + (sortedDist b j) ^ 2 ≤ (R : ℝ) ^ 2 := by
  classical
  simp only [sortedColHeight]
  set S := (Finset.range (2 * R)).filter fun k =>
    (sortedDist a i) ^ 2 + (sortedDist b k) ^ 2 ≤ (R : ℝ) ^ 2
  split_ifs with hS
  · constructor
    · intro hle
      have hle_nat : j ≤ S.max' hS := by exact_mod_cast hle
      have hmax := (Finset.mem_filter.1 (Finset.max'_mem S hS)).2
      have hmono := sortedDist_monotone hb hle_nat
      have h0 := sortedDist_nonneg hb j
      nlinarith
    · intro hmem
      have hj_mem : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hmem⟩
      exact_mod_cast Finset.le_max' S j hj_mem
  · constructor
    · intro hle; omega
    · intro hmem
      exact absurd ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 hj, hmem⟩⟩ hS

lemma sortedColHeight_antitone {R : ℕ} {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (_hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Antitone (sortedColHeight R a b) := by
  classical
  intro i₁ i₂ h12
  simp only [sortedColHeight]
  set S₁ := (Finset.range (2 * R)).filter fun k =>
    (sortedDist a i₁) ^ 2 + (sortedDist b k) ^ 2 ≤ (R : ℝ) ^ 2
  set S₂ := (Finset.range (2 * R)).filter fun k =>
    (sortedDist a i₂) ^ 2 + (sortedDist b k) ^ 2 ≤ (R : ℝ) ^ 2
  have hsub : S₂ ⊆ S₁ := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    refine ⟨hk.1, ?_⟩
    have hmono := sortedDist_monotone ha h12
    have h0 := sortedDist_nonneg ha i₁
    nlinarith [hk.2]
  split_ifs with h2 h1
  · exact_mod_cast Finset.le_max' S₁ (S₂.max' h2) (hsub (Finset.max'_mem S₂ h2))
  · exact absurd (h2.mono hsub) h1
  · omega
  · rfl

lemma corner_ext_of_fst {ρ a b : ℝ} {p q : ℝ × ℝ}
    (hp : p ∈ corners ρ a b) (hq : q ∈ corners ρ a b) (h : p.1 = q.1) : p = q := by
  rcases le_total p.2 q.2 with h2 | h2
  · exact hp.eq_of_le hq.prop ⟨h.le, h2⟩
  · exact (hq.eq_of_le hp.prop ⟨h.ge, h2⟩).symm

/-- Key upper bound from a single occupied sorted cell `(i, j)`:
if `x_i² + y_j² ≤ R²` with `i, j < 2R`, then `|corners R a b| ≤ 4R - (i + j + 1)`. -/
theorem ncard_corners_le_of_sorted_mem {R i j : ℕ} (hR : 1 ≤ R) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hi : i < 2 * R) (hj : j < 2 * R)
    (hmem : (sortedDist a i) ^ 2 + (sortedDist b j) ^ 2 ≤ (R : ℝ) ^ 2) :
    (corners (R : ℝ) a b).ncard ≤ 4 * R - (i + j + 1) := by
  set C := corners (R : ℝ) a b
  set xi := sortedDist a i
  set yj := sortedDist b j
  have hq_mem : (xi, yj) ∈ quarterDisk (R : ℝ) a b :=
    ⟨sortedDist_mem_folded ha i, sortedDist_mem_folded hb j, hmem⟩
  set C0 : Set (ℝ × ℝ) := {p ∈ C | p.1 ≤ xi ∧ p.2 ≤ yj}
  set C1 : Set (ℝ × ℝ) := {p ∈ C | xi < p.1}
  set C2 : Set (ℝ × ℝ) := {p ∈ C | yj < p.2}
  have hcov : C ⊆ C0 ∪ (C1 ∪ C2) := by
    intro p hp
    by_cases h1 : xi < p.1
    · exact Or.inr (Or.inl ⟨hp, h1⟩)
    · by_cases h2 : yj < p.2
      · exact Or.inr (Or.inr ⟨hp, h2⟩)
      · exact Or.inl ⟨hp, not_lt.1 h1, not_lt.1 h2⟩
  have hC0_sub : C0 ⊆ {(xi, yj)} := by
    intro p ⟨hp, h1, h2⟩
    exact hp.eq_of_le hq_mem ⟨h1, h2⟩
  have hC0_card : C0.ncard ≤ 1 := by
    calc C0.ncard ≤ ({(xi, yj)} : Set (ℝ × ℝ)).ncard := Set.ncard_le_ncard hC0_sub (Set.finite_singleton _)
      _ = 1 := Set.ncard_singleton _
  have hC1_card : C1.ncard ≤ 2 * R - (i + 1) := by
    have hinj : Set.InjOn Prod.fst C1 := fun p hp q hq heq => corner_ext_of_fst hp.1 hq.1 heq
    have himg : Prod.fst '' C1 ⊆ sortedDist a '' ((Finset.Ico (i + 1) (2 * R) : Finset ℕ) : Set ℕ) := by
      rintro x ⟨p, ⟨hp, hgt⟩, rfl⟩
      have hxR : p.1 ≤ (R : ℝ) := by
        have h0 := folded_nonneg hp.prop.1
        have hsq := hp.prop.2.2
        nlinarith [sq_nonneg p.2, Nat.cast_nonneg (α := ℝ) R]
      obtain ⟨i', hi', hxi'⟩ := exists_sortedDist_eq_of_le hR ha hp.prop.1 hxR
      have hi_lt : i < i' := by
        by_contra! hle
        have := sortedDist_monotone ha hle
        linarith
      exact ⟨i', Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hi_lt, hi'⟩), hxi'⟩
    have hfin : (sortedDist a '' ((Finset.Ico (i + 1) (2 * R) : Finset ℕ) : Set ℕ)).Finite :=
      (Finset.finite_toSet _).image _
    calc C1.ncard = (Prod.fst '' C1).ncard := hinj.ncard_image.symm
      _ ≤ (sortedDist a '' ((Finset.Ico (i + 1) (2 * R) : Finset ℕ) : Set ℕ)).ncard :=
            Set.ncard_le_ncard himg hfin
      _ ≤ ((Finset.Ico (i + 1) (2 * R) : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_image_le (Finset.finite_toSet _)
      _ = 2 * R - (i + 1) := by rw [Set.ncard_coe_finset, Nat.card_Ico]
  have hC2_card : C2.ncard ≤ 2 * R - (j + 1) := by
    have hinj : Set.InjOn Prod.snd C2 := fun p hp q hq heq => corner_ext_of_snd hp.1 hq.1 heq
    have himg : Prod.snd '' C2 ⊆ sortedDist b '' ((Finset.Ico (j + 1) (2 * R) : Finset ℕ) : Set ℕ) := by
      rintro y ⟨p, ⟨hp, hgt⟩, rfl⟩
      have hyR : p.2 ≤ (R : ℝ) := by
        have h0 := folded_nonneg hp.prop.2.1
        have hsq := hp.prop.2.2
        nlinarith [sq_nonneg p.1, Nat.cast_nonneg (α := ℝ) R]
      obtain ⟨j', hj', hyj'⟩ := exists_sortedDist_eq_of_le hR hb hp.prop.2.1 hyR
      have hj_lt : j < j' := by
        by_contra! hle
        have := sortedDist_monotone hb hle
        linarith
      exact ⟨j', Finset.mem_coe.2 (Finset.mem_Ico.2 ⟨hj_lt, hj'⟩), hyj'⟩
    have hfin : (sortedDist b '' ((Finset.Ico (j + 1) (2 * R) : Finset ℕ) : Set ℕ)).Finite :=
      (Finset.finite_toSet _).image _
    calc C2.ncard = (Prod.snd '' C2).ncard := hinj.ncard_image.symm
      _ ≤ (sortedDist b '' ((Finset.Ico (j + 1) (2 * R) : Finset ℕ) : Set ℕ)).ncard :=
            Set.ncard_le_ncard himg hfin
      _ ≤ ((Finset.Ico (j + 1) (2 * R) : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_image_le (Finset.finite_toSet _)
      _ = 2 * R - (j + 1) := by rw [Set.ncard_coe_finset, Nat.card_Ico]
  have hfin0 : C0.Finite := (finite_corners (R : ℝ) a b).subset fun _ h => h.1
  have hfin1 : C1.Finite := (finite_corners (R : ℝ) a b).subset fun _ h => h.1
  have hfin2 : C2.Finite := (finite_corners (R : ℝ) a b).subset fun _ h => h.1
  have htot : C.ncard ≤ C0.ncard + C1.ncard + C2.ncard := by
    calc C.ncard ≤ (C0 ∪ (C1 ∪ C2)).ncard := Set.ncard_le_ncard hcov (hfin0.union (hfin1.union hfin2))
      _ ≤ C0.ncard + (C1 ∪ C2).ncard := Set.ncard_union_le C0 (C1 ∪ C2)
      _ ≤ C0.ncard + (C1.ncard + C2.ncard) := Nat.add_le_add_left (Set.ncard_union_le C1 C2) _
      _ = C0.ncard + C1.ncard + C2.ncard := by omega
  omega

end SortedDistances

section MaxRank

/-- Upper bound for `thm:max` on `[0, 1/2]²`. -/
lemma ncard_corners_le_quarter_of_mem_Icc {R : ℕ} (hR : 1 ≤ R) {a b : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    (corners (R : ℝ) a b).ncard ≤ 4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ := by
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
    have hinj : Set.InjOn Prod.fst (corners (1 : ℝ) a b) :=
      fun p hp q hq heq => corner_ext_of_fst hp hq heq
    have himg : Prod.fst '' corners (1 : ℝ) a b ⊆
        sortedDist a '' ((Finset.range 2 : Finset ℕ) : Set ℕ) := by
      rintro x ⟨p, hp, rfl⟩
      have hx1 : p.1 ≤ (1 : ℝ) := by
        have h0 := folded_nonneg hp.prop.1
        have hsq := hp.prop.2.2
        nlinarith [sq_nonneg p.2]
      obtain ⟨i, hi, hxi⟩ := exists_sortedDist_eq_of_le (R := 1) le_rfl ha hp.prop.1 (by simpa using hx1)
      exact ⟨i, Finset.mem_coe.2 (Finset.mem_range.2 hi), hxi⟩
    calc (corners (1 : ℝ) a b).ncard
        = (Prod.fst '' corners (1 : ℝ) a b).ncard := hinj.ncard_image.symm
      _ ≤ (sortedDist a '' ((Finset.range 2 : Finset ℕ) : Set ℕ)).ncard :=
            Set.ncard_le_ncard himg ((Finset.finite_toSet _).image _)
      _ ≤ ((Finset.range 2 : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_image_le (Finset.finite_toSet _)
      _ = 2 := by rw [Set.ncard_coe_finset, Finset.card_range]
  · have hR2 : 2 ≤ R := by omega
    have hm_ge5 : 5 ≤ m := by
      apply Nat.le_floor
      have hsq : (5 : ℝ) ^ 2 ≤ (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num)]
        have hR2' : (2 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR2
        nlinarith
      push_cast; nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R)]
    have hm_lt3R := floor_sqrt_eight_mul_lt_three_mul hR
    have hm_le : m ≤ 4 * R - 2 := by omega
    set u : ℝ := a - 1 / 4
    set v : ℝ := b - 1 / 4
    have hu : |u| ≤ 1 / 4 := abs_le.2 ⟨by dsimp only [u]; linarith [ha.1], by dsimp only [u]; linarith [ha.2]⟩
    have hv : |v| ≤ 1 / 4 := abs_le.2 ⟨by dsimp only [v]; linarith [hb.1], by dsimp only [v]; linarith [hb.2]⟩
    have hpair : ∃ i j : ℕ, i < 2 * R ∧ j < 2 * R ∧ i + j = m - 1 ∧
        sortedDist a i + sortedDist b j ≤ (m : ℝ) / 2 ∧
        |sortedDist a i - sortedDist b j| ≤ 1 := by
      rcases Nat.even_or_odd m with ⟨k, hk⟩ | ⟨k, hk⟩
      · have hk2 : m = 2 * k := by omega
        have hk_ge3 : 3 ≤ k := by omega
        have hk_lt : k < 2 * R := by omega
        have hsum1 : sortedDist a (k - 1) + sortedDist b k =
            (m : ℝ) / 2 + (-1 : ℝ) ^ (k - 1) * (u - v) := by
          simp only [sortedDist, u, v]
          have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, pow_succ]
            ring
          have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hmc : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk2
          rw [hpow, hkm, hmc]; ring
        have hsum2 : sortedDist a k + sortedDist b (k - 1) =
            (m : ℝ) / 2 - (-1 : ℝ) ^ (k - 1) * (u - v) := by
          simp only [sortedDist, u, v]
          have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_lhs => rw [hk1, pow_succ]
            ring
          have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hmc : (m : ℝ) = 2 * (k : ℝ) := by exact_mod_cast hk2
          rw [hpow, hkm, hmc]; ring
        have hdiff1 : |sortedDist a (k - 1) - sortedDist b k| ≤ 1 := by
          have hd : sortedDist a (k - 1) - sortedDist b k =
              -(1 / 2) + (-1 : ℝ) ^ (k - 1) * (u + v) := by
            simp only [sortedDist, u, v]
            have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
              have hk1 : k = (k - 1) + 1 := by omega
              conv_lhs => rw [hk1, pow_succ]
              ring
            have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
            rw [hpow, hkm]; ring
          rw [hd]
          have h1 : |(-1 : ℝ) ^ (k - 1) * (u + v)| = |u + v| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h2 : |-(1 / 2 : ℝ) + (-1 : ℝ) ^ (k - 1) * (u + v)| ≤ |-(1 / 2 : ℝ)| + |u + v| := by
            rw [← h1]; exact abs_add_le _ _
          have h3 : |u + v| ≤ |u| + |v| := abs_add_le u v
          norm_num at h2
          linarith
        have hdiff2 : |sortedDist a k - sortedDist b (k - 1)| ≤ 1 := by
          have hd : sortedDist a k - sortedDist b (k - 1) =
              1 / 2 - (-1 : ℝ) ^ (k - 1) * (u + v) := by
            simp only [sortedDist, u, v]
            have hpow : (-1 : ℝ) ^ k = -((-1 : ℝ) ^ (k - 1)) := by
              have hk1 : k = (k - 1) + 1 := by omega
              conv_lhs => rw [hk1, pow_succ]
              ring
            have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
            rw [hpow, hkm]; ring
          rw [hd]
          have h1 : |(-1 : ℝ) ^ (k - 1) * (u + v)| = |u + v| := by
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have h2 : |(1 / 2 : ℝ) - (-1 : ℝ) ^ (k - 1) * (u + v)| ≤ |(1 / 2 : ℝ)| + |u + v| := by
            rw [← h1]; exact abs_sub _ _
          have h3 : |u + v| ≤ |u| + |v| := abs_add_le u v
          norm_num at h2
          linarith
        by_cases hsign : (-1 : ℝ) ^ (k - 1) * (u - v) ≤ 0
        · exact ⟨k - 1, k, by omega, hk_lt, by omega, by linarith, hdiff1⟩
        · exact ⟨k, k - 1, hk_lt, by omega, by omega, by linarith, hdiff2⟩
      · have hk_ge2 : 2 ≤ k := by omega
        have hk_le : k + 1 < 2 * R := by omega
        have hmc : (m : ℝ) = 2 * (k : ℝ) + 1 := by exact_mod_cast hk
        have hsum_kk : sortedDist a k + sortedDist b k = (m : ℝ) / 2 + (-1 : ℝ) ^ k * (u + v) := by
          simp only [sortedDist, u, v]; rw [hmc]; ring
        have hdiff_kk : |sortedDist a k - sortedDist b k| ≤ 1 := by
          have hd : sortedDist a k - sortedDist b k = (-1 : ℝ) ^ k * (u - v) := by
            simp only [sortedDist, u, v]; ring
          rw [hd, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          have : |u - v| ≤ |u| + |v| := abs_sub u v
          linarith
        by_cases hsign : (-1 : ℝ) ^ k * (u + v) ≤ 0
        · exact ⟨k, k, by omega, by omega, by omega, by linarith, hdiff_kk⟩
        · have hkm : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
          have hpow1 : (-1 : ℝ) ^ (k - 1) = -((-1 : ℝ) ^ k) := by
            have hk1 : k = (k - 1) + 1 := by omega
            conv_rhs => rw [hk1, pow_succ]
            ring
          have hpow2 : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by rw [pow_succ]; ring
          have hsum_lo : sortedDist a (k - 1) + sortedDist b (k + 1) =
              (m : ℝ) / 2 - (-1 : ℝ) ^ k * (u + v) := by
            simp only [sortedDist, u, v]; push_cast; rw [hkm, hpow1, hpow2, hmc]; ring
          have hsum_hi : sortedDist a (k + 1) + sortedDist b (k - 1) =
              (m : ℝ) / 2 - (-1 : ℝ) ^ k * (u + v) := by
            simp only [sortedDist, u, v]; push_cast; rw [hkm, hpow1, hpow2, hmc]; ring
          set w : ℝ := (-1 : ℝ) ^ (k + 1) * (u - v)
          have hw : |w| ≤ 1 / 2 := by
            simp only [w, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            have : |u - v| ≤ |u| + |v| := abs_sub u v
            linarith
          have hd1 : sortedDist a (k - 1) - sortedDist b (k + 1) = -1 + w := by
            simp only [sortedDist, u, v, w]; push_cast; rw [hkm, hpow1, hpow2]; ring
          have hd2 : sortedDist a (k + 1) - sortedDist b (k - 1) = 1 + w := by
            simp only [sortedDist, u, v, w]; push_cast; rw [hkm, hpow1, hpow2]; ring
          rcases le_or_gt 0 w with hw0 | hw0
          · refine ⟨k - 1, k + 1, by omega, hk_le, by omega, by linarith, ?_⟩
            rw [hd1, abs_le]; constructor <;> linarith [abs_le.1 hw]
          · refine ⟨k + 1, k - 1, hk_le, by omega, by omega, by linarith, ?_⟩
            rw [hd2, abs_le]; constructor <;> linarith [abs_le.1 hw]
    obtain ⟨i, j, hi, hj, hij, hsum, hdiff⟩ := hpair
    have hgap := eight_mul_sq_sub_floor_sq_ge_four hR
    have hgap' : (m : ℝ) ^ 2 + 4 ≤ 8 * (R : ℝ) ^ 2 := by exact_mod_cast hgap
    have hsum_nonneg : 0 ≤ sortedDist a i + sortedDist b j :=
      add_nonneg (sortedDist_nonneg ha i) (sortedDist_nonneg hb j)
    have hsum_sq : (sortedDist a i + sortedDist b j) ^ 2 ≤ ((m : ℝ) / 2) ^ 2 := by
      nlinarith
    have hdiff_sq : (sortedDist a i - sortedDist b j) ^ 2 ≤ 1 := by
      have := abs_le.1 hdiff
      nlinarith
    have hmem : (sortedDist a i) ^ 2 + (sortedDist b j) ^ 2 ≤ (R : ℝ) ^ 2 := by
      have hid : 2 * ((sortedDist a i) ^ 2 + (sortedDist b j) ^ 2) =
          (sortedDist a i + sortedDist b j) ^ 2 + (sortedDist a i - sortedDist b j) ^ 2 := by ring
      nlinarith
    have hle := ncard_corners_le_of_sorted_mem hR ha hb hi hj hmem
    have : i + j + 1 = m := by omega
    rw [this] at hle
    exact hle

/-- `thm:max` (upper bound over all `(a, b) ∈ ℝ²`): `rank_F D_R(a, b) ≤ rank_F D_R(1/4, 1/4)`. -/
theorem eRank_disk_le_quarter (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) (a b : ℝ) :
    (disk F (R : ℝ) a b).eRank ≤ (disk F (R : ℝ) (1 / 4) (1 / 4)).eRank := by
  obtain ⟨a', ha', b', hb', heq⟩ := exists_reduced_centre a b
  rw [← heq (R : ℝ) F, eRank_disk, eRank_disk_quarter F hR]
  exact_mod_cast ncard_corners_le_quarter_of_mem_Icc hR ha' hb'

/-- `thm:max`: over every field `F` and integer `R ≥ 1`, the maximum rank over all `(a, b) ∈ ℝ²`
is attained at `(1/4, 1/4)` and equals `4R - ⌊√8 R⌋`. -/
theorem isGreatest_eRank_disk (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) :
    IsGreatest (Set.range fun p : ℝ × ℝ => (disk F (R : ℝ) p.1 p.2).eRank)
      ((4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℕ) : ℕ∞) := by
  refine ⟨⟨(1 / 4, 1 / 4), eRank_disk_quarter F hR⟩, ?_⟩
  rintro _ ⟨⟨a, b⟩, rfl⟩
  rw [← eRank_disk_quarter F hR]
  exact eRank_disk_le_quarter F hR a b

end MaxRank

end LatticeDisk
