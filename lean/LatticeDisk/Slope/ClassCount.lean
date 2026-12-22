import LatticeDisk.Corners
import LatticeDisk.Sawtooth.Smoothing
import LatticeDisk.Slope.Def

/-!
# Steps 1 and 2 of the Uniform Slope Theorem (`thm:slope`)

Partitions `folded a` for `a ∈ [0, 1/2]` into two unit-spaced residue classes with successor gaps
`2a` and `1 - 2a`, characterizes corners within each class pair, bounds the boundary strip
`ρ - g < x ≤ ρ` by `1`, and splits the interior corner count into the main term
`∑ min (Δ(x), h)` plus sawtooth sums `ψ(f(x) - v)` and `ψ(A(x) - v)`.
-/

namespace LatticeDisk.Slope

open LatticeDisk LatticeDisk.Sawtooth

/-- Shift `u ∈ [0, 1)` of each residue class of `folded a`: `1 - a` for gap `2a`, `a` for gap `1 - 2a`. -/
def classShift (a : ℝ) : Fin 2 → ℝ :=
  ![1 - a, a]

/-- Successor gap of each residue class of `folded a`: `2a` and `1 - 2a`. -/
def classGap (a : ℝ) : Fin 2 → ℝ :=
  gapPair a

/-- The `i`-th residue class of `folded a` (empty when its gap is `0`). -/
def foldedClass (a : ℝ) (i : Fin 2) : Set ℝ :=
  if 0 < classGap a i then Set.range (fun k : ℕ => (k : ℝ) + classShift a i) else ∅

lemma classGap_mem_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : Fin 2) :
    classGap a i ∈ Set.Icc (0 : ℝ) 1 := by
  fin_cases i <;> simp [classGap, gapPair] <;> constructor <;> linarith [ha.1, ha.2]

lemma classShift_mem_Ico {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) {i : Fin 2}
    (hg : 0 < classGap a i) : classShift a i ∈ Set.Ico (0 : ℝ) 1 := by
  fin_cases i <;> simp [classGap, gapPair, classShift] at hg ⊢ <;> constructor <;> linarith [ha.1, ha.2]

lemma foldedClass_nonneg {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) {i : Fin 2} {x : ℝ}
    (hx : x ∈ foldedClass a i) : 0 ≤ x := by
  unfold foldedClass at hx
  split_ifs at hx with hg
  · obtain ⟨k, rfl⟩ := hx
    have hu := (classShift_mem_Ico ha hg).1
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · exact hx.elim

lemma foldedClass_subset_folded {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) (i : Fin 2) :
    foldedClass a i ⊆ folded a := by
  intro x hx
  unfold foldedClass at hx
  split_ifs at hx with hg
  · obtain ⟨k, rfl⟩ := hx
    fin_cases i
    · refine ⟨(k : ℤ) + 1, ?_⟩
      simp only [classShift, Fin.zero_eta, Matrix.cons_val_zero]
      push_cast
      rw [abs_of_nonneg (by linarith [ha.2, Nat.cast_nonneg (α := ℝ) k])]
      ring
    · refine ⟨-(k : ℤ), ?_⟩
      simp only [classShift, Fin.mk_one, Matrix.cons_val_one]
      push_cast
      rw [abs_of_nonpos (by linarith [ha.1, Nat.cast_nonneg (α := ℝ) k])]
      ring
  · exact hx.elim

lemma folded_eq_union_foldedClass {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    folded a = foldedClass a 0 ∪ foldedClass a 1 := by
  apply Set.Subset.antisymm
  · rintro x ⟨m, rfl⟩
    dsimp only
    by_cases hm : 1 ≤ m
    · set k : ℕ := (m - 1).toNat
      have hk : (m : ℝ) = (k : ℝ) + 1 := by
        have h1 : (k : ℤ) = m - 1 := Int.toNat_of_nonneg (by omega)
        have h2 : ((k : ℤ) : ℝ) = (m : ℝ) - 1 := by exact_mod_cast h1
        push_cast at h2
        linarith
      have habs : |(m : ℝ) - a| = (k : ℝ) + (1 - a) := by
        rw [hk, abs_of_nonneg (by linarith [ha.2, Nat.cast_nonneg (α := ℝ) k])]
        ring
      by_cases ha0 : a = 0
      · right
        rw [habs, ha0]
        unfold foldedClass
        rw [if_pos (by simp [classGap, gapPair])]
        exact ⟨k + 1, by simp [classShift]⟩
      · left
        rw [habs]
        unfold foldedClass
        rw [if_pos (by
          simp [classGap, gapPair]
          exact lt_of_le_of_ne ha.1 (Ne.symm ha0))]
        exact ⟨k, by simp [classShift]⟩
    · set k : ℕ := (-m).toNat
      have hk : (m : ℝ) = -(k : ℝ) := by
        have h1 : (k : ℤ) = -m := Int.toNat_of_nonneg (by omega)
        have h2 : ((k : ℤ) : ℝ) = -(m : ℝ) := by exact_mod_cast h1
        push_cast at h2
        linarith
      have habs : |(m : ℝ) - a| = (k : ℝ) + a := by
        rw [hk, abs_of_nonpos (by linarith [ha.1, Nat.cast_nonneg (α := ℝ) k])]
        ring
      by_cases ha1 : a = 1 / 2
      · left
        rw [habs, ha1]
        unfold foldedClass
        rw [if_pos (by simp [classGap, gapPair])]
        exact ⟨k, by simp [classShift]; ring⟩
      · right
        rw [habs]
        unfold foldedClass
        rw [if_pos (by
          simp [classGap, gapPair]
          have : a < 1 / 2 := lt_of_le_of_ne ha.2 ha1
          linarith)]
        exact ⟨k, by simp [classShift]⟩
  · exact Set.union_subset (foldedClass_subset_folded ha 0) (foldedClass_subset_folded ha 1)

lemma foldedClass_disjoint {a : ℝ} (_ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    Disjoint (foldedClass a 0) (foldedClass a 1) := by
  rw [Set.disjoint_left]
  intro x h0 h1
  unfold foldedClass at h0 h1
  split_ifs at h0 with hg0
  · split_ifs at h1 with hg1
    · obtain ⟨k, rfl⟩ := h0
      obtain ⟨m, hm⟩ := h1
      simp only [classGap, gapPair, Matrix.cons_val_zero, Matrix.cons_val_one] at hg0 hg1
      simp only [classShift, Matrix.cons_val_zero, Matrix.cons_val_one] at hm
      have hdiff : ((m : ℤ) - (k : ℤ) - 1 : ℤ) = -2 * a := by
        push_cast; linarith
      have hlt : (-1 : ℝ) < -2 * a := by linarith
      have hgt : -2 * a < (0 : ℝ) := by linarith
      rw [← hdiff] at hlt hgt
      have hlt' : (-1 : ℤ) < (m : ℤ) - (k : ℤ) - 1 := by exact_mod_cast hlt
      have hgt' : (m : ℤ) - (k : ℤ) - 1 < (0 : ℤ) := by exact_mod_cast hgt
      omega
    · exact h1.elim
  · exact h0.elim

lemma foldedClass_succ_mem {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) {i : Fin 2} {x : ℝ}
    (hx : x ∈ foldedClass a i) : x + classGap a i ∈ folded a := by
  unfold foldedClass at hx
  split_ifs at hx with hg
  · obtain ⟨k, rfl⟩ := hx
    fin_cases i
    · refine ⟨-((k : ℤ) + 1), ?_⟩
      simp only [classShift, classGap, gapPair, Fin.zero_eta, Matrix.cons_val_zero]
      push_cast
      rw [abs_of_nonpos (by linarith [ha.1, Nat.cast_nonneg (α := ℝ) k])]
      ring
    · refine ⟨(k : ℤ) + 1, ?_⟩
      simp only [classShift, classGap, gapPair, Fin.mk_one, Matrix.cons_val_one]
      push_cast
      rw [abs_of_nonneg (by linarith [ha.2, Nat.cast_nonneg (α := ℝ) k])]
      ring
  · exact hx.elim

lemma foldedClass_succ_least {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) {i : Fin 2} {x x' : ℝ}
    (hx : x ∈ foldedClass a i) (hx' : x' ∈ folded a) (hlt : x < x') :
    x + classGap a i ≤ x' := by
  unfold foldedClass at hx
  split_ifs at hx with hg
  · obtain ⟨k, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := hx'
    fin_cases i
    · simp [classShift, classGap, gapPair] at hg hlt ⊢
      by_cases hm : 1 ≤ m
      · have habs : |(m : ℝ) - a| = (m : ℝ) - a :=
          abs_of_nonneg (by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith [ha.2])
        rw [habs] at hlt ⊢
        have hklt : ((k : ℤ) + 1 : ℤ) < m := by
          have : ((k : ℤ) + 1 : ℝ) < (m : ℝ) := by push_cast; linarith
          exact_mod_cast this
        have hkm : ((k : ℤ) + 2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show (k : ℤ) + 2 ≤ m by omega)
        push_cast at hkm
        linarith [ha.2]
      · have habs : |(m : ℝ) - a| = -(m : ℝ) + a := by
          rw [abs_of_nonpos]
          · ring
          · have : (m : ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
            linarith [ha.1]
        rw [habs] at hlt ⊢
        have hklt : (k : ℤ) < -m := by
          have : (k : ℝ) < -(m : ℝ) := by linarith [ha.2]
          exact_mod_cast this
        have hkm : ((k : ℤ) + 1 : ℝ) ≤ -(m : ℝ) := by
          exact_mod_cast (show (k : ℤ) + 1 ≤ -m by omega)
        push_cast at hkm
        linarith
    · simp [classShift, classGap, gapPair] at hg hlt ⊢
      by_cases hm : 1 ≤ m
      · have habs : |(m : ℝ) - a| = (m : ℝ) - a :=
          abs_of_nonneg (by
            have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
            linarith [ha.2])
        rw [habs] at hlt ⊢
        have hklt : (k : ℤ) < m := by
          have : (k : ℝ) < (m : ℝ) := by linarith [ha.1]
          exact_mod_cast this
        have hkm : ((k : ℤ) + 1 : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (show (k : ℤ) + 1 ≤ m by omega)
        push_cast at hkm
        linarith
      · have habs : |(m : ℝ) - a| = -(m : ℝ) + a := by
          rw [abs_of_nonpos]
          · ring
          · have : (m : ℝ) ≤ 0 := by exact_mod_cast (show m ≤ 0 by omega)
            linarith [ha.1]
        rw [habs] at hlt ⊢
        have hklt : (k : ℤ) < -m := by
          have : (k : ℝ) < -(m : ℝ) := by linarith
          exact_mod_cast this
        have hkm : ((k : ℤ) + 1 : ℝ) ≤ -(m : ℝ) := by
          exact_mod_cast (show (k : ℤ) + 1 ≤ -m by omega)
        push_cast at hkm
        linarith [ha.1]
  · exact hx.elim

/-- Corners belonging to residue class pair `(i, j)`. -/
def cornersInClass (ρ a b : ℝ) (i j : Fin 2) : Set (ℝ × ℝ) :=
  corners ρ a b ∩ (foldedClass a i ×ˢ foldedClass b j)

lemma corners_eq_biUnion_cornersInClass {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (ρ : ℝ) :
    corners ρ a b =
      (cornersInClass ρ a b 0 0 ∪ cornersInClass ρ a b 0 1) ∪
      (cornersInClass ρ a b 1 0 ∪ cornersInClass ρ a b 1 1) := by
  ext ⟨x, y⟩
  simp only [cornersInClass, Set.mem_union, Set.mem_inter_iff, Set.mem_prod]
  constructor
  · intro hp
    have hx := hp.prop.1
    have hy := hp.prop.2.1
    rw [folded_eq_union_foldedClass ha] at hx
    rw [folded_eq_union_foldedClass hb] at hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;> tauto
  · rintro ((⟨hp, _⟩ | ⟨hp, _⟩) | (⟨hp, _⟩ | ⟨hp, _⟩)) <;> exact hp

lemma ncard_corners_eq_sum_classes {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (ρ : ℝ) :
    (corners ρ a b).ncard =
      ∑ i : Fin 2, ∑ j : Fin 2, (cornersInClass ρ a b i j).ncard := by
  have hfin : ∀ i j, (cornersInClass ρ a b i j).Finite := fun i j =>
    (finite_corners ρ a b).subset Set.inter_subset_left
  have hd0 : Disjoint (cornersInClass ρ a b 0 0) (cornersInClass ρ a b 0 1) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, _, hy0⟩ ⟨_, _, hy1⟩
    exact Set.disjoint_left.mp (foldedClass_disjoint hb) hy0 hy1
  have hd1 : Disjoint (cornersInClass ρ a b 1 0) (cornersInClass ρ a b 1 1) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨_, _, hy0⟩ ⟨_, _, hy1⟩
    exact Set.disjoint_left.mp (foldedClass_disjoint hb) hy0 hy1
  have hd01 : Disjoint (cornersInClass ρ a b 0 0 ∪ cornersInClass ρ a b 0 1)
      (cornersInClass ρ a b 1 0 ∪ cornersInClass ρ a b 1 1) := by
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ (⟨_, hx0, _⟩ | ⟨_, hx0, _⟩) (⟨_, hx1, _⟩ | ⟨_, hx1, _⟩) <;>
      exact Set.disjoint_left.mp (foldedClass_disjoint ha) hx0 hx1
  rw [corners_eq_biUnion_cornersInClass ha hb ρ,
    Set.ncard_union_eq hd01 ((hfin 0 0).union (hfin 0 1)) ((hfin 1 0).union (hfin 1 1)),
    Set.ncard_union_eq hd0 (hfin 0 0) (hfin 0 1),
    Set.ncard_union_eq hd1 (hfin 1 0) (hfin 1 1)]
  simp [Fin.sum_univ_two]

/-- Characterization of corners in a class pair `(i, j)` via immediate-successor inequalities. -/
lemma mem_cornersInClass_iff {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) {ρ : ℝ} {i j : Fin 2} {p : ℝ × ℝ} :
    p ∈ cornersInClass ρ a b i j ↔
      p.1 ∈ foldedClass a i ∧ p.2 ∈ foldedClass b j ∧
      p.1 ^ 2 + p.2 ^ 2 ≤ ρ ^ 2 ∧
      ρ ^ 2 < (p.1 + classGap a i) ^ 2 + p.2 ^ 2 ∧
      ρ ^ 2 < p.1 ^ 2 + (p.2 + classGap b j) ^ 2 := by
  constructor
  · rintro ⟨hp, hxi, hyj⟩
    refine ⟨hxi, hyj, hp.prop.2.2, ?_, ?_⟩
    · by_contra! hle
      have hmem : (p.1 + classGap a i, p.2) ∈ quarterDisk ρ a b :=
        ⟨foldedClass_succ_mem ha hxi, foldedClass_subset_folded hb j hyj, hle⟩
      have hg : 0 < classGap a i := by
        unfold foldedClass at hxi
        split_ifs at hxi with h; exact h; exact hxi.elim
      have hge := hp.le_of_ge hmem ⟨by linarith, le_rfl⟩
      linarith [hge.1]
    · by_contra! hle
      have hmem : (p.1, p.2 + classGap b j) ∈ quarterDisk ρ a b :=
        ⟨foldedClass_subset_folded ha i hxi, foldedClass_succ_mem hb hyj, hle⟩
      have hh : 0 < classGap b j := by
        unfold foldedClass at hyj
        split_ifs at hyj with h; exact h; exact hyj.elim
      have hge := hp.le_of_ge hmem ⟨le_rfl, by linarith⟩
      linarith [hge.2]
  · rintro ⟨hxi, hyj, hin, houtx, houty⟩
    refine ⟨⟨⟨foldedClass_subset_folded ha i hxi, foldedClass_subset_folded hb j hyj, hin⟩, ?_⟩,
      hxi, hyj⟩
    intro q hq hle
    have hx0 : 0 ≤ p.1 := foldedClass_nonneg ha hxi
    have hy0 : 0 ≤ p.2 := foldedClass_nonneg hb hyj
    have hgx0 : 0 ≤ classGap a i := (classGap_mem_Icc ha i).1
    have hhy0 : 0 ≤ classGap b j := (classGap_mem_Icc hb j).1
    have hq1 : q.1 ≤ p.1 := by
      by_contra! hlt
      have hsucc := foldedClass_succ_least ha hxi hq.1 hlt
      have hq2 : p.2 ≤ q.2 := hle.2
      nlinarith [hq.2.2]
    have hq2 : q.2 ≤ p.2 := by
      by_contra! hlt
      have hsucc := foldedClass_succ_least hb hyj hq.2.1 hlt
      have hq1' : p.1 ≤ q.1 := hle.1
      nlinarith [hq.2.2]
    exact ⟨hq1, hq2⟩

/-- Upper quarter-circle height `f(x) = √(ρ² - x²)`. -/
noncomputable def circF (ρ x : ℝ) : ℝ := Real.sqrt (ρ ^ 2 - x ^ 2)

/-- Forward difference `Δ(x) = f(x) - f(x + g)`. -/
noncomputable def circDelta (ρ g x : ℝ) : ℝ := circF ρ x - circF ρ (x + g)

/-- Lower y-cutoff `A(x) = max(f(x + g), f(x) - h)`. -/
noncomputable def circA (ρ g h x : ℝ) : ℝ := max (circF ρ (x + g)) (circF ρ x - h)

lemma circF_sub_circA (ρ g h x : ℝ) :
    circF ρ x - circA ρ g h x = min (circDelta ρ g x) h := by
  unfold circA circDelta
  rcases le_total (circF ρ (x + g)) (circF ρ x - h) with hle | hle
  · rw [max_eq_right hle, min_eq_right (by linarith)]; ring
  · rw [max_eq_left hle, min_eq_left (by linarith)]

lemma circA_nonneg (ρ g h x : ℝ) : 0 ≤ circA ρ g h x :=
  le_trans (Real.sqrt_nonneg _) (le_max_left _ _)

lemma circA_le_circF {ρ g h x : ℝ} (hx : 0 ≤ x) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    circA ρ g h x ≤ circF ρ x := by
  unfold circA circF
  refine max_le (Real.sqrt_le_sqrt ?_) (by linarith)
  nlinarith

/-- Step 1 & Step 2 for a single nonempty class pair: exact interior count plus ≤ 1 boundary error,
rewritten in terms of `min (Δ(x), h)` and `psi`. -/
theorem cornersInClass_step2 {a b ρ : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (hρ : 1 ≤ ρ) {i j : Fin 2}
    (hg : 0 < classGap a i) (hh : 0 < classGap b j) :
    let g := classGap a i
    let h := classGap b j
    let u := classShift a i
    let v := classShift b j
    let M : ℤ := ⌊ρ - g - u⌋
    |((cornersInClass ρ a b i j).ncard : ℝ) -
      (∑ n ∈ Finset.Icc (0 : ℤ) M, min (circDelta ρ g ((n : ℝ) + u)) h -
       ∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circF ρ ((n : ℝ) + u) - v) +
       ∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circA ρ g h ((n : ℝ) + u) - v))| ≤ 1 := by
  intro g h u v M
  have hg_le : g ≤ 1 := (classGap_mem_Icc ha i).2
  have hh_le : h ≤ 1 := (classGap_mem_Icc hb j).2
  have hu : u ∈ Set.Ico (0 : ℝ) 1 := classShift_mem_Ico ha hg
  have hv : v ∈ Set.Ico (0 : ℝ) 1 := classShift_mem_Ico hb hh
  -- Split cornersInClass into interior (x ≤ ρ - g) and boundary (ρ - g < x)
  set S_int : Set (ℝ × ℝ) := {p ∈ cornersInClass ρ a b i j | p.1 ≤ ρ - g}
  set S_bd : Set (ℝ × ℝ) := {p ∈ cornersInClass ρ a b i j | ρ - g < p.1}
  have hfin_all : (cornersInClass ρ a b i j).Finite :=
    (finite_corners ρ a b).subset Set.inter_subset_left
  have hfin_int : S_int.Finite := hfin_all.subset fun _ hp => hp.1
  have hfin_bd : S_bd.Finite := hfin_all.subset fun _ hp => hp.1
  have hdisj : Disjoint S_int S_bd := by
    rw [Set.disjoint_left]
    intro p h1 h2; linarith [h1.2, h2.2]
  have hunion : cornersInClass ρ a b i j = S_int ∪ S_bd := by
    ext p
    simp only [S_int, S_bd, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro hp
      rcases le_or_gt p.1 (ρ - g) with hle | hlt
      · exact Or.inl ⟨hp, hle⟩
      · exact Or.inr ⟨hp, hlt⟩
    · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
  have hcard_split : (cornersInClass ρ a b i j).ncard = S_int.ncard + S_bd.ncard := by
    rw [hunion, Set.ncard_union_eq hdisj hfin_int hfin_bd]
  -- Bound S_bd.ncard ≤ 1 by showing S_bd.Subsingleton
  have hbd_sub : S_bd.Subsingleton := fun p hp q hq => by
    obtain ⟨hp_mem, hpx_gt⟩ := hp
    obtain ⟨hq_mem, hqx_gt⟩ := hq
    rw [mem_cornersInClass_iff ha hb] at hp_mem hq_mem
    obtain ⟨hpx_cl, hpy_cl, hpin, _, hpouty⟩ := hp_mem
    obtain ⟨hqx_cl, hqy_cl, hqin, _, hqouty⟩ := hq_mem
    have hpx_le : p.1 ≤ ρ := by
      have hp0 := foldedClass_nonneg ha hpx_cl
      nlinarith [sq_nonneg p.2]
    have hqx_le : q.1 ≤ ρ := by
      have hq0 := foldedClass_nonneg ha hqx_cl
      nlinarith [sq_nonneg q.2]
    -- Show p.1 = q.1
    have hx_eq : p.1 = q.1 := by
      unfold foldedClass at hpx_cl hqx_cl
      rw [if_pos hg] at hpx_cl hqx_cl
      obtain ⟨kp, hkp⟩ := hpx_cl
      obtain ⟨kq, hkq⟩ := hqx_cl
      have hdiff1 : (kp : ℝ) - (kq : ℝ) < 1 := by linarith
      have hdiff2 : (kq : ℝ) - (kp : ℝ) < 1 := by linarith
      have h1 : (kp : ℤ) - (kq : ℤ) < 1 := by
        exact_mod_cast (show ((kp : ℤ) - (kq : ℤ) : ℝ) < 1 by push_cast; linarith)
      have h2 : (kq : ℤ) - (kp : ℤ) < 1 := by
        exact_mod_cast (show ((kq : ℤ) - (kp : ℤ) : ℝ) < 1 by push_cast; linarith)
      have heqk : kp = kq := by omega
      rw [← hkp, ← hkq, heqk]
    -- Show p.2 = q.2
    have hy_eq : p.2 = q.2 := by
      have hp2_le : p.2 ≤ circF ρ p.1 := by
        unfold circF
        rw [← Real.sqrt_sq (foldedClass_nonneg hb hpy_cl)]
        exact Real.sqrt_le_sqrt (by linarith)
      have hq2_le : q.2 ≤ circF ρ p.1 := by
        unfold circF
        rw [← Real.sqrt_sq (foldedClass_nonneg hb hqy_cl), hx_eq]
        exact Real.sqrt_le_sqrt (by linarith)
      have hp2_gt : circF ρ p.1 - h < p.2 := by
        have h1 : circF ρ p.1 < p.2 + h := by
          unfold circF
          have hpos : 0 ≤ p.2 + h := by linarith [foldedClass_nonneg hb hpy_cl]
          rw [← Real.sqrt_sq hpos]
          exact Real.sqrt_lt_sqrt (by nlinarith [hpin, sq_nonneg p.2]) (by linarith)
        linarith
      have hq2_gt : circF ρ p.1 - h < q.2 := by
        have h1 : circF ρ p.1 < q.2 + h := by
          unfold circF
          have hpos : 0 ≤ q.2 + h := by linarith [foldedClass_nonneg hb hqy_cl]
          rw [← Real.sqrt_sq hpos, hx_eq]
          exact Real.sqrt_lt_sqrt (by nlinarith [hqin, sq_nonneg q.2]) (by linarith)
        linarith
      unfold foldedClass at hpy_cl hqy_cl
      rw [if_pos hh] at hpy_cl hqy_cl
      obtain ⟨mp, hmp⟩ := hpy_cl
      obtain ⟨mq, hmq⟩ := hqy_cl
      have h1 : (mp : ℤ) - (mq : ℤ) < 1 := by
        exact_mod_cast (show ((mp : ℤ) - (mq : ℤ) : ℝ) < 1 by push_cast; linarith)
      have h2 : (mq : ℤ) - (mp : ℤ) < 1 := by
        exact_mod_cast (show ((mq : ℤ) - (mp : ℤ) : ℝ) < 1 by push_cast; linarith)
      have heqm : mp = mq := by omega
      rw [← hmp, ← hmq, heqm]
    exact Prod.ext hx_eq hy_eq
  have hbd_le : S_bd.ncard ≤ 1 := by
    rcases S_bd.eq_empty_or_nonempty with hemp | ⟨p₀, hp₀⟩
    · simp [hemp]
    · have hsub : S_bd ⊆ {p₀} := fun p hp => Set.mem_singleton_iff.mpr (hbd_sub hp hp₀)
      simpa using Set.ncard_le_ncard hsub (Set.finite_singleton p₀)
  -- Exact count of S_int via bijection with sigma type over Finset.Icc 0 M
  let rowSet (n : ℤ) : Finset ℤ :=
    Finset.Ioc ⌊circA ρ g h ((n : ℝ) + u) - v⌋ ⌊circF ρ ((n : ℝ) + u) - v⌋
  let idxSet : Finset (Σ _n : ℤ, ℤ) := (Finset.Icc (0 : ℤ) M).sigma rowSet
  have hbij : S_int = (fun q : Σ _n : ℤ, ℤ => ((q.1 : ℝ) + u, (q.2 : ℝ) + v)) '' (idxSet : Set _) := by
    ext ⟨x, y⟩
    simp only [Set.mem_image, Finset.mem_coe, idxSet, Finset.mem_sigma, Finset.mem_Icc,
      rowSet, Finset.mem_Ioc, Sigma.exists, S_int, Set.mem_ofPred_eq,
      mem_cornersInClass_iff ha hb]
    constructor
    · rintro ⟨⟨hxi, hyj, hin, houtx, houty⟩, hxle⟩
      unfold foldedClass at hxi hyj
      rw [if_pos hg] at hxi
      rw [if_pos hh] at hyj
      obtain ⟨k, rfl⟩ := hxi
      obtain ⟨m, rfl⟩ := hyj
      refine ⟨(k : ℤ), (m : ℤ), ⟨⟨Int.natCast_nonneg k, Int.le_floor.mpr (by push_cast; linarith)⟩,
        ?_, ?_⟩, by push_cast; rfl⟩
      · -- ⌊circA - v⌋ < m  ↔  circA - v < m  ↔  circA < m + v
        rw [Int.floor_lt]
        have h1 : circF ρ ((k : ℝ) + u + g) < (m : ℝ) + v := by
          unfold circF
          have hnonneg : 0 ≤ (m : ℝ) + v := by linarith [hv.1, Nat.cast_nonneg (α := ℝ) m]
          rw [← Real.sqrt_sq hnonneg]
          have hsub : 0 ≤ ρ ^ 2 - ((k : ℝ) + u + g) ^ 2 := by
            have hk0 : 0 ≤ (k : ℝ) + u + g := by linarith [hu.1, Nat.cast_nonneg (α := ℝ) k]
            nlinarith
          exact Real.sqrt_lt_sqrt hsub (by linarith)
        have h2 : circF ρ ((k : ℝ) + u) - h < (m : ℝ) + v := by
          have h2' : circF ρ ((k : ℝ) + u) < (m : ℝ) + v + h := by
            unfold circF
            have hnonneg : 0 ≤ (m : ℝ) + v + h := by linarith [hv.1, Nat.cast_nonneg (α := ℝ) m]
            rw [← Real.sqrt_sq hnonneg]
            exact Real.sqrt_lt_sqrt (by nlinarith [hin, sq_nonneg ((m : ℝ) + v)]) (by linarith)
          linarith
        have hmax : circA ρ g h ((k : ℝ) + u) < (m : ℝ) + v := max_lt h1 h2
        push_cast
        linarith
      · -- m ≤ ⌊circF - v⌋  ↔  m ≤ circF - v  ↔  m + v ≤ circF
        rw [Int.le_floor]
        have h1 : (m : ℝ) + v ≤ circF ρ ((k : ℝ) + u) := by
          unfold circF
          have hnonneg : 0 ≤ (m : ℝ) + v := by linarith [hv.1, Nat.cast_nonneg (α := ℝ) m]
          rw [← Real.sqrt_sq hnonneg]
          exact Real.sqrt_le_sqrt (by linarith)
        push_cast
        linarith
    · rintro ⟨n, m, ⟨⟨hn0, hnM⟩, hm_gt, hm_le⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      have hx_le : (n : ℝ) + u ≤ ρ - g := by
        have := Int.le_floor.mp hnM
        linarith
      have hx_nonneg : 0 ≤ (n : ℝ) + u := by
        have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
        linarith [hu.1]
      have hA_lt : circA ρ g h ((n : ℝ) + u) < (m : ℝ) + v := by
        have := Int.floor_lt.mp hm_gt
        linarith
      have hF_ge : (m : ℝ) + v ≤ circF ρ ((n : ℝ) + u) := by
        have := Int.le_floor.mp hm_le
        linarith
      have hy_pos : 0 < (m : ℝ) + v := lt_of_le_of_lt (circA_nonneg ρ g h _) hA_lt
      have hm0 : 0 ≤ m := by
        have : (-1 : ℝ) < (m : ℝ) := by linarith [hv.2]
        have : (-1 : ℤ) < m := by exact_mod_cast this
        omega
      have hxi : (n : ℝ) + u ∈ foldedClass a i := by
        unfold foldedClass
        rw [if_pos hg]
        refine ⟨n.toNat, ?_⟩
        have h1 : ((n.toNat : ℕ) : ℝ) = (n : ℝ) := by
          have h2 : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
          exact_mod_cast h2
        dsimp only; rw [h1]
      have hyj : (m : ℝ) + v ∈ foldedClass b j := by
        unfold foldedClass
        rw [if_pos hh]
        refine ⟨m.toNat, ?_⟩
        have h1 : ((m.toNat : ℕ) : ℝ) = (m : ℝ) := by
          have h2 : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm0
          exact_mod_cast h2
        dsimp only; rw [h1]
      have hsub1 : 0 ≤ ρ ^ 2 - ((n : ℝ) + u) ^ 2 := by nlinarith
      have hsub2 : 0 ≤ ρ ^ 2 - ((n : ℝ) + u + g) ^ 2 := by nlinarith
      have hin : ((n : ℝ) + u) ^ 2 + ((m : ℝ) + v) ^ 2 ≤ ρ ^ 2 := by
        have hsq : ((m : ℝ) + v) ^ 2 ≤ (circF ρ ((n : ℝ) + u)) ^ 2 :=
          pow_le_pow_left₀ hy_pos.le hF_ge 2
        rw [circF, Real.sq_sqrt hsub1] at hsq
        linarith
      have houtx : ρ ^ 2 < ((n : ℝ) + u + g) ^ 2 + ((m : ℝ) + v) ^ 2 := by
        have h1 : circF ρ ((n : ℝ) + u + g) < (m : ℝ) + v :=
          lt_of_le_of_lt (le_max_left _ _) hA_lt
        have hsq : (circF ρ ((n : ℝ) + u + g)) ^ 2 < ((m : ℝ) + v) ^ 2 :=
          pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
        rw [circF, Real.sq_sqrt hsub2] at hsq
        linarith
      have houty : ρ ^ 2 < ((n : ℝ) + u) ^ 2 + ((m : ℝ) + v + h) ^ 2 := by
        have h1 : circF ρ ((n : ℝ) + u) < (m : ℝ) + v + h := by
          have := lt_of_le_of_lt (le_max_right _ _) hA_lt
          linarith
        have hsq : (circF ρ ((n : ℝ) + u)) ^ 2 < ((m : ℝ) + v + h) ^ 2 :=
          pow_lt_pow_left₀ h1 (Real.sqrt_nonneg _) (by norm_num)
        rw [circF, Real.sq_sqrt hsub1] at hsq
        linarith
      exact ⟨⟨hxi, hyj, hin, houtx, houty⟩, hx_le⟩
  have hinj : Function.Injective (fun q : Σ _n : ℤ, ℤ => ((q.1 : ℝ) + u, (q.2 : ℝ) + v)) := by
    rintro ⟨n₁, m₁⟩ ⟨n₂, m₂⟩ heq
    obtain ⟨h1, h2⟩ := Prod.mk.inj heq
    have hn : n₁ = n₂ := by exact_mod_cast (show (n₁ : ℝ) = (n₂ : ℝ) by linarith)
    have hm : m₁ = m₂ := by exact_mod_cast (show (m₁ : ℝ) = (m₂ : ℝ) by linarith)
    subst hn; subst hm; rfl
  have hint_card : (S_int.ncard : ℝ) =
      ∑ n ∈ Finset.Icc (0 : ℤ) M,
        (((⌊circF ρ ((n : ℝ) + u) - v⌋ - ⌊circA ρ g h ((n : ℝ) + u) - v⌋ : ℤ) : ℝ)) := by
    rw [hbij, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset,
      Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : 0 ≤ n := (Finset.mem_Icc.mp hn).1
    have hx_nonneg : 0 ≤ (n : ℝ) + u := by
      have : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn0
      linarith [hu.1]
    have hAleF : circA ρ g h ((n : ℝ) + u) ≤ circF ρ ((n : ℝ) + u) :=
      circA_le_circF hx_nonneg hg.le hh.le
    have hfl : ⌊circA ρ g h ((n : ℝ) + u) - v⌋ ≤ ⌊circF ρ ((n : ℝ) + u) - v⌋ :=
      Int.floor_mono (by linarith)
    have hcard_ioc : ((rowSet n).card : ℤ) =
        ⌊circF ρ ((n : ℝ) + u) - v⌋ - ⌊circA ρ g h ((n : ℝ) + u) - v⌋ := by
      dsimp only [rowSet]
      rw [Int.card_Ioc]
      exact Int.toNat_of_nonneg (by omega)
    exact_mod_cast hcard_ioc
  -- Rewrite each term using ⌊z⌋ = z - 1/2 - psi z
  have hterm : ∀ n ∈ Finset.Icc (0 : ℤ) M,
      (((⌊circF ρ ((n : ℝ) + u) - v⌋ - ⌊circA ρ g h ((n : ℝ) + u) - v⌋ : ℤ) : ℝ)) =
        min (circDelta ρ g ((n : ℝ) + u)) h -
        psi (circF ρ ((n : ℝ) + u) - v) +
        psi (circA ρ g h ((n : ℝ) + u) - v) := by
    intro n _
    have hfl1 : (⌊circF ρ ((n : ℝ) + u) - v⌋ : ℝ) =
        (circF ρ ((n : ℝ) + u) - v) - 1 / 2 - psi (circF ρ ((n : ℝ) + u) - v) := by
      unfold psi Int.fract; ring
    have hfl2 : (⌊circA ρ g h ((n : ℝ) + u) - v⌋ : ℝ) =
        (circA ρ g h ((n : ℝ) + u) - v) - 1 / 2 - psi (circA ρ g h ((n : ℝ) + u) - v) := by
      unfold psi Int.fract; ring
    rw [Int.cast_sub, hfl1, hfl2, ← circF_sub_circA]
    ring
  have hint_eq : (S_int.ncard : ℝ) =
      ∑ n ∈ Finset.Icc (0 : ℤ) M, min (circDelta ρ g ((n : ℝ) + u)) h -
      ∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circF ρ ((n : ℝ) + u) - v) +
      ∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circA ρ g h ((n : ℝ) + u) - v) := by
    rw [hint_card, Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hdiff : ((cornersInClass ρ a b i j).ncard : ℝ) -
      (∑ n ∈ Finset.Icc (0 : ℤ) M, min (circDelta ρ g ((n : ℝ) + u)) h -
       ∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circF ρ ((n : ℝ) + u) - v) +
       ∑ n ∈ Finset.Icc (0 : ℤ) M, psi (circA ρ g h ((n : ℝ) + u) - v)) = (S_bd.ncard : ℝ) := by
    rw [hcard_split, Nat.cast_add, hint_eq]
    ring
  rw [hdiff, abs_of_nonneg (Nat.cast_nonneg _)]
  exact_mod_cast hbd_le

end LatticeDisk.Slope
