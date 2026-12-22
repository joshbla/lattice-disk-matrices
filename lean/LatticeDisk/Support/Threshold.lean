import LatticeDisk.Support.DiskTermRank

/-!
# Exact term-rank threshold for lattice annuli (`thm:annulus-threshold`)
-/

namespace LatticeDisk

variable {a b r : ℝ} {R : ℕ}

/-- The sorted distances `d_k(t)`, `k ≥ 1`, from a reduced coordinate `t` to the integers:
`d_{2m+1}(t) = m + t` and `d_{2m+2}(t) = m + 1 - t`. -/
noncomputable def lineDist (t : ℝ) (k : ℕ) : ℝ :=
  if k % 2 = 1 then ((k / 2 : ℕ) : ℝ) + t else ((k / 2 : ℕ) : ℝ) - t

lemma lineDist_odd (t : ℝ) (m : ℕ) : lineDist t (2 * m + 1) = m + t := by
  rw [lineDist, if_pos (by omega), show (2 * m + 1) / 2 = m by omega]

lemma lineDist_even (t : ℝ) (m : ℕ) : lineDist t (2 * m + 2) = m + 1 - t := by
  rw [lineDist, if_neg (by omega), show (2 * m + 2) / 2 = m + 1 by omega]
  push_cast; ring

/-- The squared threshold `r_E² = min_{1 ≤ k ≤ n} (d_k(a)² + d_{2R+1-k}(b)²)`, with `n` the term
rank of the disk. -/
noncomputable def thresholdSq (R : ℕ) (a b : ℝ) : ℝ :=
  sInf ((fun k : ℕ => lineDist a k ^ 2 + lineDist b (2 * R + 1 - k) ^ 2) ''
    Set.Icc 1 (termRank (support R a b)))

/-- The threshold `r_E`. -/
noncomputable def threshold (R : ℕ) (a b : ℝ) : ℝ := Real.sqrt (thresholdSq R a b)

/-- The line at sorted position `k ≥ 1`. -/
def line (k : ℕ) : ℤ := if k % 2 = 1 then -((k / 2 : ℕ) : ℤ) else ((k / 2 : ℕ) : ℤ)

/-- The sorted position of a line. -/
def pos (i : ℤ) : ℕ := if i ≤ 0 then (1 - 2 * i).toNat else (2 * i).toNat

lemma line_pos (i : ℤ) : line (pos i) = i := by
  unfold line pos; split_ifs <;> omega

lemma one_le_pos (i : ℤ) : 1 ≤ pos i := by
  unfold pos; split_ifs <;> omega

lemma line_sub_sq (t : ℝ) (k : ℕ) : ((line k : ℝ) - t) ^ 2 = lineDist t k ^ 2 := by
  unfold line lineDist; split_ifs <;> simp only [Int.cast_neg, Int.cast_natCast] <;> ring

lemma line_injOn : Set.InjOn line (Set.Ici 1) := by
  intro k hk l hl h
  simp only [Set.mem_Ici] at hk hl
  unfold line at h; split_ifs at h <;> omega

lemma exists_odd_or_even {k : ℕ} (hk : 1 ≤ k) : ∃ m, k = 2 * m + 1 ∨ k = 2 * m + 2 :=
  ⟨(k - 1) / 2, by omega⟩

lemma lineDist_nonneg {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) {k : ℕ} (hk : 1 ≤ k) :
    0 ≤ lineDist t k := by
  obtain ⟨m, rfl | rfl⟩ := exists_odd_or_even hk
  · rw [lineDist_odd]; positivity
  · rw [lineDist_even]
    have : (0 : ℝ) ≤ m := by positivity
    linarith

lemma lineDist_mono {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) {k l : ℕ} (hk : 1 ≤ k)
    (hkl : k ≤ l) : lineDist t k ≤ lineDist t l := by
  induction l, hkl using Nat.le_induction with
  | base => exact le_rfl
  | succ l hl ih =>
    refine ih.trans ?_
    obtain ⟨m, rfl | rfl⟩ := exists_odd_or_even (hk.trans hl)
    · rw [lineDist_odd, show 2 * m + 1 + 1 = 2 * m + 2 by ring, lineDist_even]; linarith
    · rw [show 2 * m + 2 + 1 = 2 * (m + 1) + 1 by ring, lineDist_odd, lineDist_even]
      push_cast; linarith

lemma lineDist_sq_mono {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1 / 2) {k l : ℕ} (hk : 1 ≤ k)
    (hkl : k ≤ l) : lineDist t k ^ 2 ≤ lineDist t l ^ 2 :=
  pow_le_pow_left₀ (lineDist_nonneg h0 h1 hk) (lineDist_mono h0 h1 hk hkl) 2

lemma anti_line {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2 * R) : anti R (line k) = line (2 * R + 1 - k) := by
  unfold anti line; split_ifs <;> omega

lemma line_mem_Icc {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 2 * R) :
    line k ∈ Set.Icc (-(R : ℤ) + 1) R := by
  unfold line; rw [Set.mem_Icc]; split_ifs <;> omega

lemma pos_le {i : ℤ} (h : i ∈ Set.Icc (-(R : ℤ) + 1) R) : pos i ≤ 2 * R := by
  rw [Set.mem_Icc] at h; unfold pos; split_ifs <;> omega

lemma pos_le' {i : ℤ} (h : i ∈ Set.Icc (-(R : ℤ) + 1) (R - 1)) : pos i ≤ 2 * R - 1 := by
  rw [Set.mem_Icc] at h; unfold pos; split_ifs <;> omega

/-- The two shapes of the disk's term rank, from `thm:term-rank`. -/
lemma termRank_cases (hR : 1 ≤ R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2) :
    (termRank (support R a b) = 2 * R ∧ b ^ 2 ≤ a * (2 * R - a)) ∨
    (termRank (support R a b) = 2 * R - 1 ∧ a * (2 * R - a) < b ^ 2 ∧ 0 < b) := by
  by_cases h0 : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    exact Or.inl ⟨(termRank_disk_zero hR).2.2, by simp⟩
  · obtain ⟨-, h2, h3⟩ := termRank_disk hR ha hab hb h0
    rw [h2] at h3
    split_ifs at h3 with h
    · exact Or.inl ⟨h3, h⟩
    · refine Or.inr ⟨h3, not_le.1 h, ?_⟩
      rcases eq_or_lt_of_le (ha.trans hab) with h' | h'
      · exact absurd (Prod.ext (le_antisymm (hab.trans h'.symm.le) ha) h'.symm) h0
      · exact h'

section

variable (hR : 1 ≤ R) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1 / 2)

include hR ha hab hb

lemma termRank_bounds : 2 * R - 1 ≤ termRank (support R a b) ∧ termRank (support R a b) ≤ 2 * R := by
  rcases termRank_cases hR ha hab hb with ⟨h, -⟩ | ⟨h, -⟩ <;> omega

/-- The minimum defining `r_E²` is attained. -/
lemma thresholdSq_mem : ∃ k, 1 ≤ k ∧ k ≤ termRank (support R a b) ∧
    thresholdSq R a b = lineDist a k ^ 2 + lineDist b (2 * R + 1 - k) ^ 2 := by
  have h := termRank_bounds hR ha hab hb
  have hne : ((fun k : ℕ => lineDist a k ^ 2 + lineDist b (2 * R + 1 - k) ^ 2) ''
      Set.Icc 1 (termRank (support R a b))).Nonempty := ⟨_, 1, ⟨le_rfl, by omega⟩, rfl⟩
  obtain ⟨k, ⟨h1, h2⟩, h3⟩ := hne.csInf_mem ((Set.finite_Icc _ _).image _)
  exact ⟨k, h1, h2, h3.symm⟩

omit hR ha hab hb in
lemma thresholdSq_le {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ termRank (support R a b)) :
    thresholdSq R a b ≤ lineDist a k ^ 2 + lineDist b (2 * R + 1 - k) ^ 2 :=
  csInf_le ((Set.finite_Icc _ _).image _).bddBelow ⟨k, ⟨hk, hk'⟩, rfl⟩

lemma matched_mem_support {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ termRank (support R a b)) :
    (line k, line (2 * R + 1 - k)) ∈ support R a b := by
  have hk2 : k ≤ 2 * R := hk'.trans (termRank_bounds hR ha hab hb).2
  rw [← anti_line hk hk2]
  refine anti_mem_support ha hab hb (line_mem_Icc hk hk2) fun h => ?_
  rcases termRank_cases hR ha hab hb with ⟨-, h1⟩ | ⟨h1, -⟩
  · exact h1
  · exfalso
    unfold line at h; split_ifs at h <;> omega

lemma matched_mem_annulus (hr : r ^ 2 < thresholdSq R a b) {k : ℕ} (hk : 1 ≤ k)
    (hk' : k ≤ termRank (support R a b)) :
    (line k, line (2 * R + 1 - k)) ∈ annulus R r a b := by
  refine ⟨?_, matched_mem_support hR ha hab hb hk hk'⟩
  simp only [line_sub_sq]
  exact hr.trans_le (thresholdSq_le hk hk')

omit hR ha hab hb in
lemma sq_lt_thresholdSq (hr0 : 0 ≤ r) (hr : r < threshold R a b) : r ^ 2 < thresholdSq R a b :=
  (Real.lt_sqrt hr0).1 hr

/-- `thm:annulus-threshold`, first claim: below the threshold nothing is lost. -/
theorem termRank_annulus_of_lt (hr0 : 0 ≤ r) (hr : r < threshold R a b) :
    termRank (annulus R r a b) = termRank (support R a b) := by
  refine le_antisymm (termRank_mono (finite_support _ _ _) (annulus_subset_support _ _ _ _)) ?_
  have hn := termRank_bounds hR ha hab hb
  have := le_termRank_of_injOn (finite_annulus R r a b)
    (Finset.Icc 1 (termRank (support R a b))) line (fun k => line (2 * R + 1 - k))
    (line_injOn.mono fun k hk => (Finset.mem_Icc.1 hk).1)
    (fun k hk l hl h => by
      rw [Finset.mem_coe, Finset.mem_Icc] at hk hl
      have := line_injOn (Set.mem_Ici.2 (by omega)) (Set.mem_Ici.2 (by omega)) h
      omega)
    fun k hk => matched_mem_annulus hR ha hab hb (sq_lt_thresholdSq hr0 hr)
      (Finset.mem_Icc.1 hk).1 (Finset.mem_Icc.1 hk).2
  simpa using this

/-- `thm:annulus-threshold`, second claim: at and above the threshold the term rank drops. -/
theorem termRank_annulus_lt (hrR : r < R) (hr : threshold R a b ≤ r) :
    termRank (annulus R r a b) ≤ termRank (support R a b) - 1 := by
  classical
  have hb0 : 0 ≤ b := ha.trans hab
  have ha1 : a ≤ 1 / 2 := hab.trans hb
  obtain ⟨k, hk, hkn, he⟩ := thresholdSq_mem hR ha hab hb
  have hr0 : 0 ≤ r := (Real.sqrt_nonneg _).trans hr
  have hr2 : lineDist a k ^ 2 + lineDist b (2 * R + 1 - k) ^ 2 ≤ r ^ 2 := by
    rw [← he]; exact (Real.sqrt_le_left hr0).1 hr
  have hn := termRank_bounds hR ha hab hb
  -- the deleted corner block
  have hblock : ∀ i j, (i, j) ∈ annulus R r a b → pos i ≤ k → pos j ≤ 2 * R + 1 - k → False := by
    intro i j hij hi hj
    have h1 : r ^ 2 < ((i : ℝ) - a) ^ 2 + ((j : ℝ) - b) ^ 2 := hij.1
    rw [← line_pos i, ← line_pos j, line_sub_sq, line_sub_sq] at h1
    have h2 := lineDist_sq_mono ha ha1 (one_le_pos i) hi
    have h3 := lineDist_sq_mono hb0 hb (one_le_pos j) hj
    linarith
  by_cases h0 : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    have hτ := (termRank_disk_zero hR).2.2
    have hrR2 : r ^ 2 < (R : ℝ) ^ 2 := pow_lt_pow_left₀ hrR hr0 (by norm_num)
    have hlast : lineDist 0 (2 * R) = R := by
      obtain ⟨m, rfl⟩ : ∃ m, R = m + 1 := ⟨R - 1, by omega⟩
      rw [show 2 * (m + 1) = 2 * m + 2 by ring, lineDist_even]; push_cast; ring
    have hk1 : k ≠ 2 * R := by
      rintro rfl
      rw [hlast] at hr2
      nlinarith [sq_nonneg (lineDist 0 (2 * R + 1 - 2 * R))]
    have hk2 : k ≠ 1 := by
      rintro rfl
      rw [show 2 * R + 1 - 1 = 2 * R by omega, hlast] at hr2
      nlinarith [sq_nonneg (lineDist 0 1)]
    have hcov := termRank_le_of_cover (S := annulus R r 0 0)
      (insert 0 ((Finset.Ioc k (2 * R - 1)).image line))
      (insert 0 ((Finset.Ioc (2 * R + 1 - k) (2 * R - 1)).image line)) ?_
    · have h1 := Finset.card_insert_le (0 : ℤ) ((Finset.Ioc k (2 * R - 1)).image line)
      have h2 := Finset.card_insert_le (0 : ℤ)
        ((Finset.Ioc (2 * R + 1 - k) (2 * R - 1)).image line)
      have h3 := (Finset.card_image_le (s := Finset.Ioc k (2 * R - 1)) (f := line))
      have h4 := (Finset.card_image_le (s := Finset.Ioc (2 * R + 1 - k) (2 * R - 1)) (f := line))
      rw [Nat.card_Ioc] at h3 h4
      omega
    · intro i j hij
      by_cases hi : i = 0
      · left; simp [hi]
      by_cases hj : j = 0
      · right; simp [hj]
      have h2 : i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 := by
        have : ((i : ℝ) - 0) ^ 2 + ((j : ℝ) - 0) ^ 2 ≤ (R : ℝ) ^ 2 := hij.2
        simp only [sub_zero] at this
        exact_mod_cast this
      have hi2 : 0 < i ^ 2 := by positivity
      have hj2 : 0 < j ^ 2 := by positivity
      have hbd : ∀ x : ℤ, x ^ 2 < (R : ℤ) ^ 2 → x ∈ Set.Icc (-(R : ℤ) + 1) (R - 1) := by
        intro x hx
        have := abs_lt.1 (abs_lt_of_sq_lt_sq hx (by positivity))
        exact ⟨by omega, by omega⟩
      have hi3 := pos_le' (hbd i (by linarith))
      have hj3 := pos_le' (hbd j (by linarith))
      by_cases hik : pos i ≤ k
      · right
        refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨pos j, ?_, line_pos j⟩)
        exact Finset.mem_Ioc.2 ⟨not_le.1 fun h => hblock i j hij hik h, hj3⟩
      · left
        exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨pos i,
          Finset.mem_Ioc.2 ⟨not_le.1 hik, hi3⟩, line_pos i⟩)
  · have hb1 : 0 < b := by
      rcases eq_or_lt_of_le hb0 with h | h
      · exact absurd (Prod.ext (le_antisymm (hab.trans h.symm.le) ha) h.symm) h0
      · exact h
    obtain ⟨hc, hrw, hτ⟩ := termRank_disk hR ha hab hb h0
    have hrows := rows_support_eq hR ha ha1 hb1 hb
    have hcov := termRank_le_of_cover (S := annulus R r a b)
      ((Finset.Ioc k (termRank (support R a b))).image line)
      ((Finset.Ioc (2 * R + 1 - k) (2 * R)).image line) ?_
    · have h3 := (Finset.card_image_le (s := Finset.Ioc k (termRank (support R a b))) (f := line))
      have h4 := (Finset.card_image_le (s := Finset.Ioc (2 * R + 1 - k) (2 * R)) (f := line))
      rw [Nat.card_Ioc] at h3 h4
      omega
    · intro i j hij
      have hi1 : pos i ≤ termRank (support R a b) := by
        have h1 : i ∈ rows (support R a b) := mem_rows.2 ⟨j, hij.2⟩
        rw [hτ, hrw]
        rw [hrows] at h1
        split_ifs at h1 ⊢ with h
        exacts [pos_le h1, pos_le' h1]
      have hj1 : pos j ≤ 2 * R := by
        have h1 : j ∈ cols (support R a b) := mem_cols.2 ⟨i, hij.2⟩
        rw [cols_support] at h1
        exact pos_le (mem_Icc_of_mem_rows hR hb ha hb1 ha1 h1)
      by_cases hik : pos i ≤ k
      · right
        exact Finset.mem_image.2 ⟨pos j, Finset.mem_Ioc.2
          ⟨not_le.1 fun h => hblock i j hij hik h, hj1⟩, line_pos j⟩
      · left
        exact Finset.mem_image.2 ⟨pos i, Finset.mem_Ioc.2 ⟨not_le.1 hik, hi1⟩, line_pos i⟩

/-- `thm:annulus-threshold`: `s² / 2 ≤ r_E²` with `s = R - (b - a)`. -/
theorem le_thresholdSq : (R - (b - a)) ^ 2 / 2 ≤ thresholdSq R a b := by
  obtain ⟨k, hk, hkn, he⟩ := thresholdSq_mem hR ha hab hb
  have hn := termRank_bounds hR ha hab hb
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [he]
  have h1 : R - (b - a) ≤ lineDist a k + lineDist b (2 * R + 1 - k) := by
    obtain ⟨m, rfl | rfl⟩ := exists_odd_or_even hk
    · obtain ⟨p, rfl⟩ : ∃ p, R = m + p + 1 := ⟨R - m - 1, by omega⟩
      rw [show 2 * (m + p + 1) + 1 - (2 * m + 1) = 2 * p + 2 by omega, lineDist_odd,
        lineDist_even]
      push_cast; linarith
    · obtain ⟨p, rfl⟩ : ∃ p, R = m + p + 1 := ⟨R - m - 1, by omega⟩
      rw [show 2 * (m + p + 1) + 1 - (2 * m + 2) = 2 * p + 1 by omega, lineDist_odd,
        lineDist_even]
      push_cast; linarith
  have h2 : 0 ≤ R - (b - a) := by linarith
  nlinarith [sq_nonneg (lineDist a k - lineDist b (2 * R + 1 - k)),
    mul_self_le_mul_self h2 h1]

/-- `thm:annulus-threshold`: `r_E² ≤ (s² + 1) / 2` with `s = R - (b - a)`. -/
theorem thresholdSq_le_half : thresholdSq R a b ≤ ((R - (b - a)) ^ 2 + 1) / 2 := by
  have hn := termRank_bounds hR ha hab hb
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  obtain ⟨m, hm⟩ : ∃ m, m = ⌈((R : ℝ) - 1 - a - b) / 2⌉ := ⟨_, rfl⟩
  have h1 : ((R : ℝ) - 1 - a - b) / 2 ≤ m := hm ▸ Int.le_ceil _
  have h2 : (m : ℝ) < ((R : ℝ) - 1 - a - b) / 2 + 1 := hm ▸ Int.ceil_lt_add_one _
  have h3 : 0 ≤ m := by
    have : (-1 : ℝ) < m := by linarith
    have : -1 < m := by exact_mod_cast this
    omega
  have h4 : m + 1 ≤ R := by
    have h5 : (2 * m : ℝ) < R + 1 := by linarith
    have h5 : 2 * m < R + 1 := by exact_mod_cast h5
    rcases eq_or_lt_of_le hR with h | h
    · subst h; push_cast at h5 ⊢; omega
    · omega
  lift m to ℕ using h3
  obtain ⟨p, hp⟩ : ∃ p, R = m + p + 1 := ⟨R - m - 1, by omega⟩
  refine (thresholdSq_le (k := 2 * m + 1) (by omega) (by omega)).trans ?_
  rw [show 2 * R + 1 - (2 * m + 1) = 2 * p + 2 by omega, lineDist_odd, lineDist_even]
  have hp' : (R : ℝ) = m + p + 1 := by exact_mod_cast hp
  push_cast at h1 h2
  rw [hp'] at h1 h2 ⊢
  have h6 : -1 ≤ (m : ℝ) + a - (p + 1 - b) := by linarith
  have h7 : (m : ℝ) + a - (p + 1 - b) ≤ 1 := by linarith
  nlinarith [mul_nonneg (by linarith : 0 ≤ 1 + ((m : ℝ) + a - (p + 1 - b)))
    (by linarith : 0 ≤ 1 - ((m : ℝ) + a - (p + 1 - b)))]

/-- `thm:annulus-threshold`: `r_E = (R - (b - a)) / √2 + O(1/R)`, with constant `1`. -/
theorem abs_threshold_sub_le : |threshold R a b - (R - (b - a)) / Real.sqrt 2| ≤ 1 / R := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have h1 := le_thresholdSq hR ha hab hb
  have h2 := thresholdSq_le_half hR ha hab hb
  have hs : 0 < Real.sqrt 2 := by positivity
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set s := R - (b - a) with hsdef
  have hs0 : (R : ℝ) / 2 ≤ s := by linarith
  set t := s / Real.sqrt 2 with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hs.le
  have ht2 : t ^ 2 = s ^ 2 / 2 := by rw [ht, div_pow, hs2]
  have hE0 : 0 ≤ threshold R a b := Real.sqrt_nonneg _
  have hE2 : threshold R a b ^ 2 = thresholdSq R a b :=
    Real.sq_sqrt (le_trans (by positivity) h1)
  have hle : t ≤ threshold R a b := by
    refine le_of_sq_le_sq ?_ hE0; rw [ht2, hE2]; exact h1
  rw [abs_of_nonneg (by linarith), le_div_iff₀ (by linarith)]
  have htR : (R : ℝ) / 4 ≤ t := by
    rw [ht, le_div_iff₀ hs]
    have : Real.sqrt 2 ≤ 2 := by nlinarith
    nlinarith
  have hmul : (threshold R a b - t) * (threshold R a b + t) ≤ 1 / 2 := by nlinarith
  nlinarith

/-- `thm:annulus-threshold`: `r < (R - 1/2) / √2` always lies below the threshold. -/
theorem lt_threshold_of_lt (hr0 : 0 ≤ r) (hr : r < (R - 1 / 2) / Real.sqrt 2) :
    r < threshold R a b := by
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  rw [threshold, Real.lt_sqrt hr0]
  refine lt_of_lt_of_le ?_ (le_thresholdSq hR ha hab hb)
  have h1 : r ^ 2 < ((R - 1 / 2) / Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ hr hr0 (by norm_num)
  rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
  nlinarith

/-- `thm:annulus-threshold`, last claim: the annulus has the same minimal box as the disk. -/
theorem annulus_box (hr0 : 0 ≤ r)
    (h : (r < threshold R a b ∧ 4 ≤ R) ∨ (r < (R - 1) / Real.sqrt 2 ∧ 2 ≤ R)) :
    rows (annulus R r a b) = rows (support R a b) ∧
    cols (annulus R r a b) = cols (support R a b) := by
  have hb0 : 0 ≤ b := ha.trans hab
  have ha1 : a ≤ 1 / 2 := hab.trans hb
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have hR2 : 2 ≤ R := by omega
  have hR2' : (2 : ℝ) ≤ R := by exact_mod_cast hR2
  have hs : 0 < Real.sqrt 2 := by positivity
  have hrt : r < threshold R a b := by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩
    · exact h
    · refine lt_threshold_of_lt hR ha hab hb hr0 (h.trans_le ?_)
      gcongr; norm_num
  have hrE := sq_lt_thresholdSq hr0 hrt
  -- the cell in column `0` used when the last row is empty
  have hrcol : r ^ 2 < (R - 1 : ℝ) ^ 2 := by
    rcases h with ⟨-, h4⟩ | ⟨h, -⟩
    · have h4' : (4 : ℝ) ≤ R := by exact_mod_cast h4
      have := thresholdSq_le_half hR ha hab hb
      nlinarith
    · have h1 : r ^ 2 < ((R - 1) / Real.sqrt 2) ^ 2 := pow_lt_pow_left₀ h hr0 (by norm_num)
      rw [div_pow, Real.sq_sqrt (by norm_num)] at h1
      nlinarith
  have hn := termRank_bounds hR ha hab hb
  have hsub := annulus_subset_support (R : ℝ) r a b
  by_cases h0 : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    have hτ := (termRank_disk_zero hR).2.2
    have key : ∀ i, i ∈ rows (support R 0 0) → ∃ j, (i, j) ∈ annulus R r 0 0 := by
      intro i hi
      rw [mem_rows_support le_rfl (by norm_num)] at hi
      have hi2 : (i : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by simpa using hi
      by_cases h1 : i ∈ Set.Icc (-(R : ℤ) + 1) R
      · have := matched_mem_annulus hR le_rfl le_rfl (by norm_num) hrE (one_le_pos i)
          (hτ ▸ pos_le h1)
        rw [line_pos] at this
        exact ⟨_, this⟩
      · have h2 : i ^ 2 ≤ (R : ℤ) ^ 2 := by exact_mod_cast hi2
        have h3 := abs_le.1 (abs_le_of_sq_le_sq h2 (by positivity))
        have h4 : i = -(R : ℤ) := by
          rw [Set.mem_Icc] at h1; omega
        refine ⟨0, ?_, ?_⟩ <;> subst h4 <;> push_cast <;> nlinarith
    have hrow : rows (annulus R r 0 0) = rows (support R 0 0) :=
      Set.Subset.antisymm (Set.image_mono hsub) fun i hi => mem_rows.2 (key i hi)
    refine ⟨hrow, ?_⟩
    rw [cols_support, ← hrow]
    ext i
    simp [mem_rows, mem_cols, annulus, add_comm]
  · have hb1 : 0 < b := by
      rcases eq_or_lt_of_le hb0 with h | h
      · exact absurd (Prod.ext (le_antisymm (hab.trans h.symm.le) ha) h.symm) h0
      · exact h
    obtain ⟨hc, hrw, hτ⟩ := termRank_disk hR ha hab hb h0
    have hrows := rows_support_eq hR ha ha1 hb1 hb
    constructor
    · refine Set.Subset.antisymm (Set.image_mono hsub) fun i hi => ?_
      have hi1 : pos i ≤ termRank (support R a b) := by
        rw [hτ, hrw]
        rw [hrows] at hi
        split_ifs at hi ⊢ with h
        exacts [pos_le hi, pos_le' hi]
      have := matched_mem_annulus hR ha hab hb hrE (one_le_pos i) hi1
      rw [line_pos] at this
      exact mem_rows.2 ⟨_, this⟩
    · refine Set.Subset.antisymm (Set.image_mono hsub) fun j hj => ?_
      rw [cols_support] at hj
      have hj1 := pos_le (mem_Icc_of_mem_rows hR hb ha hb1 ha1 hj)
      have hj2 := one_le_pos j
      by_cases hk : 2 * R + 1 - pos j ≤ termRank (support R a b)
      · have := matched_mem_annulus hR ha hab hb hrE (k := 2 * R + 1 - pos j) (by omega) hk
        rw [show 2 * R + 1 - (2 * R + 1 - pos j) = pos j by omega, line_pos] at this
        exact mem_cols.2 ⟨_, this⟩
      · have hj3 : pos j = 1 := by omega
        have hj4 : j = 0 := by rw [← line_pos j, hj3]; rfl
        subst hj4
        refine mem_cols.2 ⟨-(R : ℤ) + 1, ?_, ?_⟩
        · push_cast; nlinarith
        · push_cast; nlinarith

end

end LatticeDisk
