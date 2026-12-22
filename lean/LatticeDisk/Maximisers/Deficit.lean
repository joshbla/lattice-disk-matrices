import LatticeDisk.Maximisers.Def

/-!
# Exact deficit identity and characterisation of `𝓜_R` (`lem:deficit`)

Proves Lemma `lem:deficit` of `paper/main.tex`:
- Exact deficit identity expressing `rank_F D_R(a, b)` for any split index `k ∈ {0, ..., 2R - 1}`
  with `c_k ≥ 0`.
- Necessary and sufficient characterisation of `(a, b) ∈ 𝓜_R` for `R ≥ 2` in terms of a split
  index `k ∈ {⌊m/2⌋ - 1, ⌊m/2⌋, ⌊m/2⌋ + 1}` and conditions (i)–(iii).
-/

namespace LatticeDisk.Maximisers

open LatticeDisk

/-! ### Link between corner count and sorted column heights `c_i` -/

lemma sortedColHeight_zero_nonneg {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (hab : (a, b) ∈ Omega) :
    0 ≤ sortedColHeight R a b 0 := by
  have h0 : (0 : ℤ) ≤ sortedColHeight R a b 0 := by
    rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) from rfl,
      le_sortedColHeight_iff hab.1 hab.2 (by omega)]
    rw [show (0 : ℕ) = 2 * 0 from rfl, sortedDist_even, sortedDist_even]
    simp only [Nat.cast_zero, zero_add]
    have hR' : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
    nlinarith [hab.1.1, hab.1.2, hab.2.1, hab.2.2]
  exact h0

lemma antitone_image_card_eq {f : ℕ → ℤ} (hf : Antitone f) (n : ℕ) :
    (((Finset.range (n + 1)).image f).card : ℤ) =
      1 + ∑ i ∈ Finset.range n, (if f i = f (i + 1) then (0 : ℤ) else 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.range_add_one, Finset.image_insert]
    rw [Finset.sum_range_succ]
    by_cases heq : f k = f (k + 1)
    · have hmem : f (k + 1) ∈ (Finset.range (k + 1)).image f :=
        Finset.mem_image.2 ⟨k, Finset.mem_range.2 (Nat.lt_succ_self k), heq⟩
      rw [Finset.insert_eq_of_mem hmem, if_pos heq, add_zero, ih]
    · have hnot : f (k + 1) ∉ (Finset.range (k + 1)).image f := by
        intro hmem
        rcases Finset.mem_image.1 hmem with ⟨j, hj, hfj⟩
        have hjk : j ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
        have h1 : f k ≤ f j := hf hjk
        have h2 : f (k + 1) ≤ f k := hf (Nat.le_succ k)
        exact heq (le_antisymm (by linarith) h2)
      rw [Finset.card_insert_of_notMem hnot, if_neg heq]
      push_cast
      linarith

/-- For `R ≥ 1` and `(a, b) ∈ Ω`, `|corners R a b|` equals the number of distinct values
taken by `sortedColHeight R a b` on `{0, ..., imax}` where `imax = max {i < 2R : c_i ≥ 0}`. -/
lemma ncard_corners_eq_image_card {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (hab : (a, b) ∈ Omega)
    {imax : ℕ} (himax_lt : imax < 2 * R) (himax_nonneg : 0 ≤ sortedColHeight R a b imax)
    (himax_max : ∀ i < 2 * R, 0 ≤ sortedColHeight R a b i → i ≤ imax) :
    (corners (R : ℝ) a b).ncard =
      ((Finset.range (imax + 1)).image (sortedColHeight R a b)).card := by
  have ha : a ∈ Set.Icc (0 : ℝ) (1 / 2) := hab.1
  have hb : b ∈ Set.Icc (0 : ℝ) (1 / 2) := hab.2
  set c := sortedColHeight R a b
  set S : Finset ℤ := (Finset.range (imax + 1)).image c
  have hS_bounds : ∀ k ∈ S, 0 ≤ k ∧ k.toNat < 2 * R := by
    intro k hk
    rcases Finset.mem_image.1 hk with ⟨i, hi, rfl⟩
    have hi_le : i ≤ imax := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have h0 : 0 ≤ c i := le_trans himax_nonneg (sortedColHeight_antitone ha hb hi_le)
    have hlt : c i < 2 * (R : ℤ) := sortedColHeight_lt hR a b i
    exact ⟨h0, by omega⟩
  have hinj_y : Set.InjOn (fun k : ℤ => sortedDist b k.toNat) (S : Set ℤ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    dsimp only at heq
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hk₁) with ⟨i₁, hi₁, rfl⟩
    rcases Finset.mem_image.1 (Finset.mem_coe.1 hk₂) with ⟨i₂, hi₂, rfl⟩
    have hb₁ := hS_bounds (c i₁) (Finset.mem_coe.1 hk₁)
    have hb₂ := hS_bounds (c i₂) (Finset.mem_coe.1 hk₂)
    have h1_in : (sortedDist a i₁) ^ 2 + (sortedDist b (c i₁).toNat) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [← le_sortedColHeight_iff ha hb hb₁.2]
      exact (Int.toNat_of_nonneg hb₁.1).le
    have h2_in : (sortedDist a i₂) ^ 2 + (sortedDist b (c i₂).toNat) ^ 2 ≤ (R : ℝ) ^ 2 := by
      rw [← le_sortedColHeight_iff ha hb hb₂.2]
      exact (Int.toNat_of_nonneg hb₂.1).le
    have hle12 : ((c i₂).toNat : ℤ) ≤ c i₁ := by
      change ((c i₂).toNat : ℤ) ≤ sortedColHeight R a b i₁
      rw [le_sortedColHeight_iff ha hb hb₂.2, ← heq]
      exact h1_in
    have hle21 : ((c i₁).toNat : ℤ) ≤ c i₂ := by
      change ((c i₁).toNat : ℤ) ≤ sortedColHeight R a b i₂
      rw [le_sortedColHeight_iff ha hb hb₁.2, heq]
      exact h2_in
    omega
  have himg_eq : Prod.snd '' corners (R : ℝ) a b =
      (fun k : ℤ => sortedDist b k.toNat) '' (S : Set ℤ) := by
    ext y
    simp only [Set.mem_image, Finset.mem_coe]
    constructor
    · rintro ⟨p, hp, rfl⟩
      have hxR : p.1 ≤ (R : ℝ) := by
        have h0 := folded_nonneg hp.prop.1
        nlinarith [hp.prop.2.2, sq_nonneg p.2, Nat.cast_nonneg (α := ℝ) R]
      have hyR : p.2 ≤ (R : ℝ) := by
        have h0 := folded_nonneg hp.prop.2.1
        nlinarith [hp.prop.2.2, sq_nonneg p.1, Nat.cast_nonneg (α := ℝ) R]
      obtain ⟨i, hi, hxi⟩ := exists_sortedDist_eq_of_le hR ha hp.prop.1 hxR
      obtain ⟨j, hj, hyj⟩ := exists_sortedDist_eq_of_le hR hb hp.prop.2.1 hyR
      have hj_le : (j : ℤ) ≤ c i := by
        change (j : ℤ) ≤ sortedColHeight R a b i
        rw [le_sortedColHeight_iff ha hb hj, hxi, hyj]
        exact hp.prop.2.2
      have hci_nonneg : 0 ≤ c i := le_trans (Nat.cast_nonneg j) hj_le
      have hi_le : i ≤ imax := himax_max i hi hci_nonneg
      have hci_mem : c i ∈ S := Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩
      have hci_lt : (c i).toNat < 2 * R := (hS_bounds (c i) hci_mem).2
      have hci_in : (sortedDist a i) ^ 2 + (sortedDist b (c i).toNat) ^ 2 ≤ (R : ℝ) ^ 2 := by
        rw [← le_sortedColHeight_iff ha hb hci_lt]
        exact (Int.toNat_of_nonneg hci_nonneg).le
      have hq_mem : (p.1, sortedDist b (c i).toNat) ∈ quarterDisk (R : ℝ) a b :=
        ⟨hp.prop.1, sortedDist_mem_folded hb _, by rw [← hxi]; exact hci_in⟩
      have hy_le : p.2 ≤ sortedDist b (c i).toNat := by
        rw [← hyj]
        exact sortedDist_monotone hb (by omega)
      have heq := hp.eq_of_le hq_mem ⟨le_rfl, hy_le⟩
      exact ⟨c i, hci_mem, (congrArg Prod.snd heq).symm⟩
    · rintro ⟨k, hk, rfl⟩
      rcases Finset.mem_image.1 hk with ⟨i, hi, rfl⟩
      have hbk := hS_bounds (c i) hk
      have hci_in : (sortedDist a i) ^ 2 + (sortedDist b (c i).toNat) ^ 2 ≤ (R : ℝ) ^ 2 := by
        rw [← le_sortedColHeight_iff ha hb hbk.2]
        exact (Int.toNat_of_nonneg hbk.1).le
      have hq_mem : (sortedDist a i, sortedDist b (c i).toNat) ∈ quarterDisk (R : ℝ) a b :=
        ⟨sortedDist_mem_folded ha i, sortedDist_mem_folded hb _, hci_in⟩
      obtain ⟨p, hle, hp⟩ := (finite_quarterDisk (R : ℝ) a b).exists_le_maximal hq_mem
      have hyR : p.2 ≤ (R : ℝ) := by
        have h0 := folded_nonneg hp.prop.2.1
        nlinarith [hp.prop.2.2, sq_nonneg p.1, Nat.cast_nonneg (α := ℝ) R]
      obtain ⟨j, hj, hyj⟩ := exists_sortedDist_eq_of_le hR hb hp.prop.2.1 hyR
      have hj_in : (sortedDist a i) ^ 2 + (sortedDist b j) ^ 2 ≤ (R : ℝ) ^ 2 := by
        have h0 := sortedDist_nonneg ha i
        have h1 : sortedDist a i ≤ p.1 := hle.1
        rw [hyj]
        nlinarith [hp.prop.2.2]
      have hj_le : (j : ℤ) ≤ c i := (le_sortedColHeight_iff ha hb hj).2 hj_in
      have hp2_le : p.2 ≤ sortedDist b (c i).toNat := by
        rw [← hyj]
        exact sortedDist_monotone hb (by omega)
      exact ⟨p, hp, le_antisymm hp2_le hle.2⟩
  have hinj_snd : Set.InjOn Prod.snd (corners (R : ℝ) a b) :=
    fun p hp q hq h => corner_ext_of_snd hp hq h
  calc (corners (R : ℝ) a b).ncard
      = (Prod.snd '' corners (R : ℝ) a b).ncard := hinj_snd.ncard_image.symm
    _ = ((fun k : ℤ => sortedDist b k.toNat) '' (S : Set ℤ)).ncard := by rw [himg_eq]
    _ = (S : Set ℤ).ncard := hinj_y.ncard_image
    _ = S.card := Set.ncard_coe_finset S

/-! ### `lem:deficit`, part 1: exact deficit identity -/

/-- Telescoping sum for an integer sequence. -/
private lemma sum_sub_succ (f : ℕ → ℤ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (f i - f (i + 1)) = f 0 - f k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- `lem:deficit`, exact deficit identity (in terms of `corners.ncard`). -/
theorem deficit_identity_corners {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (hab : (a, b) ∈ Omega)
    {k : ℕ} (hk_lt : k < 2 * R) (hk_nonneg : 0 ≤ sortedColHeight R a b k) :
    ((corners (R : ℝ) a b).ncard : ℤ) =
      4 * (R : ℤ) - ((k : ℤ) + sortedColHeight R a b k + 1)
      - (2 * (R : ℤ) - 1 - sortedColHeight R a b 0)
      - (if sortedColHeight R a b (2 * R - 1) = -1 then 1 else 0)
      - ∑ i ∈ Finset.range k, max (sortedColHeight R a b i - sortedColHeight R a b (i + 1) - 1) 0
      - ∑ i ∈ Finset.Ico k (2 * R - 1),
          (if sortedColHeight R a b i = sortedColHeight R a b (i + 1) then (1 : ℤ) else 0) := by
  classical
  set c := sortedColHeight R a b
  have hc_anti : Antitone c := sortedColHeight_antitone hab.1 hab.2
  let P := (Finset.range (2 * R)).filter fun i => 0 ≤ c i
  have hP_ne : P.Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), sortedColHeight_zero_nonneg hR hab⟩⟩
  set imax := P.max' hP_ne
  have himax_mem := Finset.mem_filter.1 (Finset.max'_mem P hP_ne)
  have himax_lt : imax < 2 * R := Finset.mem_range.1 himax_mem.1
  have himax_nonneg : 0 ≤ c imax := himax_mem.2
  have himax_max : ∀ i < 2 * R, 0 ≤ c i → i ≤ imax := fun i hi h0 =>
    Finset.le_max' P i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, h0⟩)
  have hk_le_imax : k ≤ imax := himax_max k hk_lt hk_nonneg
  rw [ncard_corners_eq_image_card hR hab himax_lt himax_nonneg himax_max,
    antitone_image_card_eq hc_anti imax]
  -- Split `∑ i ∈ range imax` at `k ≤ imax`
  rw [← Finset.sum_range_add_sum_Ico _ hk_le_imax]
  have hpart1 : ∑ i ∈ Finset.range k, (if c i = c (i + 1) then (0 : ℤ) else 1) =
      (c 0 - c k) - ∑ i ∈ Finset.range k, max (c i - c (i + 1) - 1) 0 := by
    rw [← sum_sub_succ c k, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hge : c (i + 1) ≤ c i := hc_anti (Nat.le_succ i)
    by_cases heq : c i = c (i + 1)
    · rw [if_pos heq, heq, sub_self]; simp
    · rw [if_neg heq]
      have hpos : 1 ≤ c i - c (i + 1) := by omega
      rw [max_eq_left (by omega)]
      omega
  have hpart2 : ∑ i ∈ Finset.Ico k imax, (if c i = c (i + 1) then (0 : ℤ) else 1) =
      ((imax : ℤ) - (k : ℤ)) -
        ∑ i ∈ Finset.Ico k imax, (if c i = c (i + 1) then (1 : ℤ) else 0) := by
    have hcard : ∑ _i ∈ Finset.Ico k imax, (1 : ℤ) = (imax : ℤ) - (k : ℤ) := by
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      omega
    rw [← hcard, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> omega
  have hextend : ((imax : ℤ) - (k : ℤ)) -
        ∑ i ∈ Finset.Ico k imax, (if c i = c (i + 1) then (1 : ℤ) else 0) =
      (2 * (R : ℤ) - 1 - (k : ℤ)) - (if c (2 * R - 1) = -1 then 1 else 0) -
        ∑ i ∈ Finset.Ico k (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) := by
    by_cases hfull : imax = 2 * R - 1
    · rw [hfull]
      have hne : c (2 * R - 1) ≠ -1 := by rw [← hfull]; omega
      rw [if_neg hne]
      omega
    · have himax_lt' : imax < 2 * R - 1 := by omega
      have htail : ∀ i, imax < i → i < 2 * R → c i = -1 := by
        intro i hi1 hi2
        have hge : -1 ≤ c i := sortedColHeight_ge_neg_one R a b i
        have hnot : ¬ (0 ≤ c i) := fun h0 => by have := himax_max i hi2 h0; omega
        omega
      have hc_end : c (2 * R - 1) = -1 := htail (2 * R - 1) himax_lt' (by omega)
      rw [if_pos hc_end]
      have hsplit1 : ∑ i ∈ Finset.Ico k (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) =
          ∑ i ∈ Finset.Ico k imax, (if c i = c (i + 1) then (1 : ℤ) else 0) +
          ∑ i ∈ Finset.Ico imax (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) :=
        (Finset.sum_Ico_consecutive _ hk_le_imax himax_lt'.le).symm
      have hsplit2 : ∑ i ∈ Finset.Ico imax (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) =
          (if c imax = c (imax + 1) then (1 : ℤ) else 0) +
          ∑ i ∈ Finset.Ico (imax + 1) (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) := by
        rw [Finset.sum_eq_sum_Ico_succ_bot himax_lt']
      have hjump : c imax ≠ c (imax + 1) := by
        rw [htail (imax + 1) (by omega) (by omega)]; omega
      have hconst1 : ∑ i ∈ Finset.Ico (imax + 1) (2 * R - 1),
          (if c i = c (i + 1) then (1 : ℤ) else 0) =
          ∑ _i ∈ Finset.Ico (imax + 1) (2 * R - 1), (1 : ℤ) := by
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_Ico] at hi
        rw [htail i (by omega) (by omega), htail (i + 1) (by omega) (by omega), if_pos rfl]
      rw [hsplit1, hsplit2, if_neg hjump, zero_add, hconst1]
      simp only [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
      omega
  rw [hpart1, hpart2, hextend]
  ring

/-- `lem:deficit`, exact deficit identity stated for `rank_F D_R(a, b)` over any field `F`. -/
theorem deficit_identity (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R)
    {a b : ℝ} (hab : (a, b) ∈ Omega)
    {k : ℕ} (hk_lt : k < 2 * R) (hk_nonneg : 0 ≤ sortedColHeight R a b k) :
    (((disk F (R : ℝ) a b).eRank.toNat : ℕ) : ℤ) =
      4 * (R : ℤ) - ((k : ℤ) + sortedColHeight R a b k + 1)
      - (2 * (R : ℤ) - 1 - sortedColHeight R a b 0)
      - (if sortedColHeight R a b (2 * R - 1) = -1 then 1 else 0)
      - ∑ i ∈ Finset.range k, max (sortedColHeight R a b i - sortedColHeight R a b (i + 1) - 1) 0
      - ∑ i ∈ Finset.Ico k (2 * R - 1),
          (if sortedColHeight R a b i = sortedColHeight R a b (i + 1) then (1 : ℤ) else 0) := by
  rw [eRank_disk, ENat.toNat_natCast]
  exact deficit_identity_corners hR hab hk_lt hk_nonneg

/-! ### `lem:deficit`, part 2: characterisation of `𝓜_R` for `R ≥ 2` -/

/-- Witness split index from the proof of `thm:max`: for `R ≥ 2` and `(a, b) ∈ Ω`, there exists
`k ∈ {⌊m/2⌋ - 1, ⌊m/2⌋, ⌊m/2⌋ + 1}` with `k < 2R`, `1 ≤ c_k`, and `k + c_k ≥ m - 1`. -/
lemma exists_split_index {R : ℕ} (hR : 2 ≤ R) {a b : ℝ} (hab : (a, b) ∈ Omega) :
    ∃ k : ℕ, k ∈ ({m R / 2 - 1, m R / 2, m R / 2 + 1} : Finset ℕ) ∧
      k < 2 * R ∧ 1 ≤ sortedColHeight R a b k ∧
      (m R : ℤ) - 1 ≤ (k : ℤ) + sortedColHeight R a b k := by
  have hR1 : 1 ≤ R := by omega
  have hm5 : 5 ≤ m R := m_ge_five hR
  have hm_lt : m R < 3 * R := m_lt_three_mul hR1
  have hm_le : m R ≤ 4 * R - 2 := by omega
  set u : ℝ := a - 1 / 4
  set v : ℝ := b - 1 / 4
  have hu : |u| ≤ 1 / 4 := abs_sub_quarter_le_of_mem_Icc hab.1
  have hv : |v| ≤ 1 / 4 := abs_sub_quarter_le_of_mem_Icc hab.2
  have hpair : ∃ i j : ℕ, i ∈ ({m R / 2 - 1, m R / 2, m R / 2 + 1} : Finset ℕ) ∧
      i < 2 * R ∧ j < 2 * R ∧ 1 ≤ j ∧ i + j = m R - 1 ∧
      sortedDist a i + sortedDist b j ≤ (m R : ℝ) / 2 ∧
      |sortedDist a i - sortedDist b j| ≤ 1 := by
    rcases Nat.even_or_odd (m R) with ⟨l, hl⟩ | ⟨l, hl⟩
    · have hl2 : m R = 2 * l := by omega
      have hdiv : m R / 2 = l := by omega
      have hl3 : 3 ≤ l := by omega
      have hl_lt : l < 2 * R := by omega
      have hpow : (-1 : ℝ) ^ l = -((-1 : ℝ) ^ (l - 1)) := by
        have h1 : l = (l - 1) + 1 := by omega
        conv_lhs => rw [h1, pow_succ]
        ring
      have hlm : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
      have hmc : (m R : ℝ) = 2 * (l : ℝ) := by exact_mod_cast hl2
      have hsum1 : sortedDist a (l - 1) + sortedDist b l =
          (m R : ℝ) / 2 + (-1 : ℝ) ^ (l - 1) * (u - v) := by
        simp only [sortedDist, u, v]; rw [hpow, hlm, hmc]; ring
      have hsum2 : sortedDist a l + sortedDist b (l - 1) =
          (m R : ℝ) / 2 - (-1 : ℝ) ^ (l - 1) * (u - v) := by
        simp only [sortedDist, u, v]; rw [hpow, hlm, hmc]; ring
      have huv_abs : |u + v| ≤ 1 / 2 := le_trans (abs_add_le u v) (by linarith)
      have hdiff1 : |sortedDist a (l - 1) - sortedDist b l| ≤ 1 := by
        have hd : sortedDist a (l - 1) - sortedDist b l =
            -(1 / 2) + (-1 : ℝ) ^ (l - 1) * (u + v) := by
          simp only [sortedDist, u, v]; rw [hpow, hlm]; ring
        rw [hd]
        have h1 : |(-1 : ℝ) ^ (l - 1) * (u + v)| = |u + v| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc |-(1 / 2 : ℝ) + (-1 : ℝ) ^ (l - 1) * (u + v)|
            ≤ |-(1 / 2 : ℝ)| + |(-1 : ℝ) ^ (l - 1) * (u + v)| := abs_add_le _ _
          _ ≤ 1 := by rw [h1]; norm_num; linarith
      have hdiff2 : |sortedDist a l - sortedDist b (l - 1)| ≤ 1 := by
        have hd : sortedDist a l - sortedDist b (l - 1) =
            1 / 2 - (-1 : ℝ) ^ (l - 1) * (u + v) := by
          simp only [sortedDist, u, v]; rw [hpow, hlm]; ring
        rw [hd]
        have h1 : |(-1 : ℝ) ^ (l - 1) * (u + v)| = |u + v| := by
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        calc |(1 / 2 : ℝ) - (-1 : ℝ) ^ (l - 1) * (u + v)|
            ≤ |(1 / 2 : ℝ)| + |(-1 : ℝ) ^ (l - 1) * (u + v)| := abs_sub _ _
          _ ≤ 1 := by rw [h1]; norm_num; linarith
      by_cases hsign : (-1 : ℝ) ^ (l - 1) * (u - v) ≤ 0
      · exact ⟨l - 1, l, by rw [hdiv]; simp, by omega, hl_lt, by omega, by omega,
          by linarith, hdiff1⟩
      · exact ⟨l, l - 1, by rw [hdiv]; simp, hl_lt, by omega, by omega, by omega,
          by linarith, hdiff2⟩
    · have hdiv : m R / 2 = l := by omega
      have hl2 : 2 ≤ l := by omega
      have hl_lt : l + 1 < 2 * R := by omega
      have hmc : (m R : ℝ) = 2 * (l : ℝ) + 1 := by exact_mod_cast hl
      have hsum_ll : sortedDist a l + sortedDist b l = (m R : ℝ) / 2 + (-1 : ℝ) ^ l * (u + v) := by
        simp only [sortedDist, u, v]; rw [hmc]; ring
      have hdiff_ll : |sortedDist a l - sortedDist b l| ≤ 1 := by
        have hd : sortedDist a l - sortedDist b l = (-1 : ℝ) ^ l * (u - v) := by
          simp only [sortedDist, u, v]; ring
        rw [hd, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        linarith [abs_sub u v]
      by_cases hsign : (-1 : ℝ) ^ l * (u + v) ≤ 0
      · exact ⟨l, l, by rw [hdiv]; simp, by omega, by omega, by omega, by omega,
          by linarith, hdiff_ll⟩
      · have hlm : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
        have hpow1 : (-1 : ℝ) ^ (l - 1) = -((-1 : ℝ) ^ l) := by
          have h1 : l = (l - 1) + 1 := by omega
          conv_rhs => rw [h1, pow_succ]
          ring
        have hpow2 : (-1 : ℝ) ^ (l + 1) = -((-1 : ℝ) ^ l) := by rw [pow_succ]; ring
        have hsum_lo : sortedDist a (l - 1) + sortedDist b (l + 1) =
            (m R : ℝ) / 2 - (-1 : ℝ) ^ l * (u + v) := by
          simp only [sortedDist, u, v]; push_cast; rw [hlm, hpow1, hpow2, hmc]; ring
        have hsum_hi : sortedDist a (l + 1) + sortedDist b (l - 1) =
            (m R : ℝ) / 2 - (-1 : ℝ) ^ l * (u + v) := by
          simp only [sortedDist, u, v]; push_cast; rw [hlm, hpow1, hpow2, hmc]; ring
        set w : ℝ := (-1 : ℝ) ^ (l + 1) * (u - v)
        have hw : |w| ≤ 1 / 2 := by
          simp only [w, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
          linarith [abs_sub u v]
        have hd1 : sortedDist a (l - 1) - sortedDist b (l + 1) = -1 + w := by
          simp only [sortedDist, u, v, w]; push_cast; rw [hlm, hpow1, hpow2]; ring
        have hd2 : sortedDist a (l + 1) - sortedDist b (l - 1) = 1 + w := by
          simp only [sortedDist, u, v, w]; push_cast; rw [hlm, hpow1, hpow2]; ring
        rcases le_or_gt 0 w with hw0 | hw0
        · refine ⟨l - 1, l + 1, by rw [hdiv]; simp, by omega, hl_lt, by omega, by omega,
            by linarith, ?_⟩
          rw [hd1, abs_le]; constructor <;> linarith [abs_le.1 hw]
        · refine ⟨l + 1, l - 1, by rw [hdiv]; simp, hl_lt, by omega, by omega, by omega,
            by linarith, ?_⟩
          rw [hd2, abs_le]; constructor <;> linarith [abs_le.1 hw]
  obtain ⟨i, j, hi_mem, hi_lt, hj_lt, hj1, hij, hsum, hdiff⟩ := hpair
  have hgap : (m R : ℝ) ^ 2 + 4 ≤ 8 * (R : ℝ) ^ 2 := by
    have := four_le_deltaMinus hR1
    have hlt := m_sq_lt R hR1
    unfold deltaMinus at this
    exact_mod_cast (show (m R) ^ 2 + 4 ≤ 8 * R ^ 2 by omega)
  have hsum_nonneg : 0 ≤ sortedDist a i + sortedDist b j :=
    add_nonneg (sortedDist_nonneg hab.1 i) (sortedDist_nonneg hab.2 j)
  have hsum_sq : (sortedDist a i + sortedDist b j) ^ 2 ≤ ((m R : ℝ) / 2) ^ 2 := by nlinarith
  have hdiff_sq : (sortedDist a i - sortedDist b j) ^ 2 ≤ 1 := by
    have := abs_le.1 hdiff; nlinarith
  have hmem : (sortedDist a i) ^ 2 + (sortedDist b j) ^ 2 ≤ (R : ℝ) ^ 2 := by
    have hid : 2 * ((sortedDist a i) ^ 2 + (sortedDist b j) ^ 2) =
        (sortedDist a i + sortedDist b j) ^ 2 + (sortedDist a i - sortedDist b j) ^ 2 := by ring
    nlinarith
  have hj_le : (j : ℤ) ≤ sortedColHeight R a b i :=
    (le_sortedColHeight_iff hab.1 hab.2 hj_lt).2 hmem
  exact ⟨i, hi_mem, hi_lt, by omega, by omega⟩

/-- Equivalence of the two forms of `lem:deficit`(ii): `i + c_i ≤ m - 1` for all `i < 2R`
iff `x_i² + y_j² > R²` on the diagonal `i + j = m`. -/
lemma colHeight_sum_le_iff_diag_out {R : ℕ} (hR : 1 ≤ R) {a b : ℝ} (hab : (a, b) ∈ Omega) :
    (∀ i < 2 * R, (i : ℤ) + sortedColHeight R a b i ≤ (m R : ℤ) - 1) ↔
      (∀ i j : ℕ, i < 2 * R → j < 2 * R → i + j = m R →
        (R : ℝ) ^ 2 < (sortedDist a i) ^ 2 + (sortedDist b j) ^ 2) := by
  have h2R_le_m : 2 * R ≤ m R := two_mul_le_m R
  constructor
  · intro h i j hi hj hij
    by_contra! hle
    have hj_le : (j : ℤ) ≤ sortedColHeight R a b i :=
      (le_sortedColHeight_iff hab.1 hab.2 hj).2 hle
    have := h i hi
    omega
  · intro h i hi
    by_contra! hgt
    set j : ℕ := m R - i
    have hi_le_m : i ≤ m R := by omega
    have hij : i + j = m R := by omega
    have hci_lt : sortedColHeight R a b i < 2 * (R : ℤ) := sortedColHeight_lt hR a b i
    have hj_lt : j < 2 * R := by omega
    have hj_le : (j : ℤ) ≤ sortedColHeight R a b i := by omega
    have hin : (sortedDist a i) ^ 2 + (sortedDist b j) ^ 2 ≤ (R : ℝ) ^ 2 :=
      (le_sortedColHeight_iff hab.1 hab.2 hj_lt).1 hj_le
    linarith [h i j hi hj_lt hij]

/-- `lem:deficit`, characterisation of `𝓜_R` for `R ≥ 2`:
`(a, b) ∈ 𝓜_R` iff there exists `k ∈ {⌊m/2⌋ - 1, ⌊m/2⌋, ⌊m/2⌋ + 1}` with `c_k ≥ 0` satisfying
(i) `c_0 = 2R - 1` and `c_{2R-1} ≥ 0`,
(ii) `i + c_i ≤ m - 1` for all `0 ≤ i ≤ 2R - 1` with `k + c_k = m - 1`, and
(iii) `c_i - c_{i+1} ≤ 1` for `0 ≤ i ≤ k - 1` and `c_i - c_{i+1} ≥ 1` for `k ≤ i ≤ 2R - 2`. -/
theorem mem_maxSet_iff_deficit {R : ℕ} (hR : 2 ≤ R) {a b : ℝ} (hab : (a, b) ∈ Omega) :
    (a, b) ∈ maxSet R ↔
      ∃ k : ℕ, k ∈ ({m R / 2 - 1, m R / 2, m R / 2 + 1} : Finset ℕ) ∧
        0 ≤ sortedColHeight R a b k ∧
        (sortedColHeight R a b 0 = 2 * (R : ℤ) - 1 ∧ 0 ≤ sortedColHeight R a b (2 * R - 1)) ∧
        ((∀ i < 2 * R, (i : ℤ) + sortedColHeight R a b i ≤ (m R : ℤ) - 1) ∧
          (k : ℤ) + sortedColHeight R a b k = (m R : ℤ) - 1) ∧
        ((∀ i < k, sortedColHeight R a b i - sortedColHeight R a b (i + 1) ≤ 1) ∧
          (∀ i, k ≤ i → i ≤ 2 * R - 2 →
            1 ≤ sortedColHeight R a b i - sortedColHeight R a b (i + 1))) := by
  have hR1 : 1 ≤ R := by omega
  have hm_lt : m R < 3 * R := m_lt_three_mul hR1
  have h2R_le_m : 2 * R ≤ m R := two_mul_le_m R
  have hm_le_4R : m R ≤ 4 * R := by omega
  set c := sortedColHeight R a b
  have hc_anti : Antitone c := sortedColHeight_antitone hab.1 hab.2
  have hk_lt_of_mem : ∀ k ∈ ({m R / 2 - 1, m R / 2, m R / 2 + 1} : Finset ℕ), k < 2 * R := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    omega
  constructor
  · intro hmem
    have hrank : ((corners (R : ℝ) a b).ncard : ℤ) = 4 * (R : ℤ) - (m R : ℤ) := by
      have h2 : (corners (R : ℝ) a b).ncard = 4 * R - m R := hmem.2
      rw [h2, Nat.cast_sub hm_le_4R]
      push_cast; rfl
    -- Step 1: `i + c_i ≤ m - 1` for all `i < 2R`
    have hii : ∀ i < 2 * R, (i : ℤ) + c i ≤ (m R : ℤ) - 1 := by
      intro i hi
      by_cases hci : 0 ≤ c i
      · have hid : ((corners (R : ℝ) a b).ncard : ℤ) =
            4 * (R : ℤ) - ((i : ℤ) + c i + 1) - (2 * (R : ℤ) - 1 - c 0)
            - (if c (2 * R - 1) = -1 then 1 else 0)
            - ∑ j ∈ Finset.range i, max (c j - c (j + 1) - 1) 0
            - ∑ j ∈ Finset.Ico i (2 * R - 1), (if c j = c (j + 1) then (1 : ℤ) else 0) :=
          deficit_identity_corners hR1 hab hi hci
        have hd1 : 0 ≤ 2 * (R : ℤ) - 1 - c 0 := by
          have : c 0 < 2 * (R : ℤ) := sortedColHeight_lt hR1 a b 0
          omega
        have hd2 : (0 : ℤ) ≤ (if c (2 * R - 1) = -1 then 1 else 0) := by split_ifs <;> omega
        have hd3 : 0 ≤ ∑ j ∈ Finset.range i, max (c j - c (j + 1) - 1) 0 :=
          Finset.sum_nonneg fun _ _ => le_max_right _ _
        have hd4 : 0 ≤ ∑ j ∈ Finset.Ico i (2 * R - 1), (if c j = c (j + 1) then (1 : ℤ) else 0) :=
          Finset.sum_nonneg fun _ _ => by split_ifs <;> omega
        linarith
      · have : -1 ≤ c i := sortedColHeight_ge_neg_one R a b i
        omega
    -- Step 2: pick split index `k` from `exists_split_index`
    obtain ⟨k, hk_mem, hk_lt, hk_ge1, hk_sum_ge⟩ := exists_split_index hR hab
    have hk_sum_eq : (k : ℤ) + c k = (m R : ℤ) - 1 := le_antisymm (hii k hk_lt) hk_sum_ge
    have hid : ((corners (R : ℝ) a b).ncard : ℤ) =
        4 * (R : ℤ) - ((k : ℤ) + c k + 1) - (2 * (R : ℤ) - 1 - c 0)
        - (if c (2 * R - 1) = -1 then 1 else 0)
        - ∑ i ∈ Finset.range k, max (c i - c (i + 1) - 1) 0
        - ∑ i ∈ Finset.Ico k (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) :=
      deficit_identity_corners hR1 hab hk_lt (by omega)
    have hd1 : 0 ≤ 2 * (R : ℤ) - 1 - c 0 := by
      have : c 0 < 2 * (R : ℤ) := sortedColHeight_lt hR1 a b 0
      omega
    have hd2 : (0 : ℤ) ≤ (if c (2 * R - 1) = -1 then 1 else 0) := by split_ifs <;> omega
    have hd3 : 0 ≤ ∑ i ∈ Finset.range k, max (c i - c (i + 1) - 1) 0 :=
      Finset.sum_nonneg fun _ _ => le_max_right _ _
    have hd4 : 0 ≤ ∑ i ∈ Finset.Ico k (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) :=
      Finset.sum_nonneg fun _ _ => by split_ifs <;> omega
    have hsum0 : (2 * (R : ℤ) - 1 - c 0) + (if c (2 * R - 1) = -1 then 1 else 0) +
        (∑ i ∈ Finset.range k, max (c i - c (i + 1) - 1) 0) +
        (∑ i ∈ Finset.Ico k (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0)) = 0 := by
      linarith
    have h1_zero : 2 * (R : ℤ) - 1 - c 0 = 0 := by linarith
    have h2_zero : (if c (2 * R - 1) = -1 then (1 : ℤ) else 0) = 0 := by linarith
    have h3_zero : ∑ i ∈ Finset.range k, max (c i - c (i + 1) - 1) 0 = 0 := by linarith
    have h4_zero : ∑ i ∈ Finset.Ico k (2 * R - 1),
        (if c i = c (i + 1) then (1 : ℤ) else 0) = 0 := by linarith
    refine ⟨k, hk_mem, by omega, ⟨by omega, ?_⟩, ⟨hii, hk_sum_eq⟩, ⟨?_, ?_⟩⟩
    · have hne : c (2 * R - 1) ≠ -1 := by
        intro h; rw [if_pos h] at h2_zero; norm_num at h2_zero
      have hge : -1 ≤ c (2 * R - 1) := sortedColHeight_ge_neg_one R a b (2 * R - 1)
      omega
    · intro i hi
      have h0 : max (c i - c (i + 1) - 1) 0 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => le_max_right _ _).1 h3_zero i
          (Finset.mem_range.2 hi)
      have hle : c i - c (i + 1) - 1 ≤ 0 := by linarith [le_max_left (c i - c (i + 1) - 1) 0]
      omega
    · intro i hki hi2
      have h0 : (if c i = c (i + 1) then (1 : ℤ) else 0) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> omega).1 h4_zero i
          (Finset.mem_Ico.2 ⟨hki, by omega⟩)
      have hne : c i ≠ c (i + 1) := by intro h; rw [if_pos h] at h0; norm_num at h0
      have hge : c (i + 1) ≤ c i := hc_anti (Nat.le_succ i)
      omega
  · rintro ⟨k, hk_mem, hk_nonneg, ⟨hc0, hc_end⟩, ⟨_, hk_sum⟩, ⟨hdrop, hrep⟩⟩
    refine ⟨hab, ?_⟩
    have hk_lt := hk_lt_of_mem k hk_mem
    have hid : ((corners (R : ℝ) a b).ncard : ℤ) =
        4 * (R : ℤ) - ((k : ℤ) + c k + 1) - (2 * (R : ℤ) - 1 - c 0)
        - (if c (2 * R - 1) = -1 then 1 else 0)
        - ∑ i ∈ Finset.range k, max (c i - c (i + 1) - 1) 0
        - ∑ i ∈ Finset.Ico k (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) :=
      deficit_identity_corners hR1 hab hk_lt hk_nonneg
    have hne : c (2 * R - 1) ≠ -1 := by omega
    have h3 : ∑ i ∈ Finset.range k, max (c i - c (i + 1) - 1) 0 = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have := hdrop i (Finset.mem_range.1 hi)
      exact max_eq_right (by omega)
    have h4 : ∑ i ∈ Finset.Ico k (2 * R - 1), (if c i = c (i + 1) then (1 : ℤ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [Finset.mem_Ico] at hi
      have := hrep i hi.1 (by omega)
      rw [if_neg (by omega)]
    rw [hc0, if_neg hne, h3, h4, hk_sum] at hid
    dsimp only
    omega

end LatticeDisk.Maximisers
