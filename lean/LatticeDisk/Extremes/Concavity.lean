import LatticeDisk.Corners

/-!
# Discrete concavity and arithmetic lemmas for lattice disk ranks

This file provides:
- Arithmetic facts for `⌊√2 * R⌋₊`, `⌊√8 * R⌋₊`, and `round (√2 * R)`.
- A general discrete concavity theorem counting the maximal points of a shifted uniform grid
  `{(i + γx, j + γy) : i, j ∈ ℕ, (i + γx)² + (j + γy)² ≤ R2}` as `Lx + Ly + 1 - M`.
-/

namespace LatticeDisk

section Arithmetic

lemma sq_ne_two_mul_sq {R : ℕ} (hR : 1 ≤ R) (k : ℕ) : k ^ 2 ≠ 2 * R ^ 2 := by
  intro h
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hcast : ((k : ℝ)) ^ 2 = 2 * (R : ℝ) ^ 2 := by exact_mod_cast h
  have hdiv : ((k : ℝ) / R) ^ 2 = 2 := by
    field_simp [hRpos.ne']
    linarith
  have hsqrt : Real.sqrt 2 = (k : ℝ) / R := by
    rw [← hdiv, Real.sqrt_sq (by positivity)]
  have hrat : (Real.sqrt 2) = (((k : ℚ) / (R : ℚ) : ℚ) : ℝ) := by
    push_cast
    exact hsqrt
  exact irrational_sqrt_two ⟨(k : ℚ) / (R : ℚ), hrat.symm⟩

lemma sq_ne_eight_mul_sq {R : ℕ} (hR : 1 ≤ R) (k : ℕ) : k ^ 2 ≠ 8 * R ^ 2 := by
  have h2R : 1 ≤ 2 * R := by omega
  have h := sq_ne_two_mul_sq h2R k
  intro hk
  apply h
  linarith

lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

lemma floor_sqrt_eight_sq_lt {R : ℕ} (hR : 1 ≤ R) :
    ⌊Real.sqrt 8 * (R : ℝ)⌋₊ ^ 2 < 8 * R ^ 2 := by
  set m := ⌊Real.sqrt 8 * (R : ℝ)⌋₊
  have hm_le : (m : ℝ) ≤ Real.sqrt 8 * (R : ℝ) := Nat.floor_le (by positivity)
  have hsq : (m : ℝ) ^ 2 ≤ 8 * (R : ℝ) ^ 2 := by
    have h8 : (Real.sqrt 8 * (R : ℝ)) ^ 2 = 8 * (R : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith [sq_nonneg ((Real.sqrt 8 * (R : ℝ)) - (m : ℝ))]
  have hsq_nat : m ^ 2 ≤ 8 * R ^ 2 := by exact_mod_cast hsq
  exact lt_of_le_of_ne hsq_nat (sq_ne_eight_mul_sq hR m)

lemma floor_sqrt_two_sq_lt {R : ℕ} (hR : 1 ≤ R) :
    ⌊Real.sqrt 2 * (R : ℝ)⌋₊ ^ 2 < 2 * R ^ 2 := by
  set m := ⌊Real.sqrt 2 * (R : ℝ)⌋₊
  have hm_le : (m : ℝ) ≤ Real.sqrt 2 * (R : ℝ) := Nat.floor_le (by positivity)
  have hsq : (m : ℝ) ^ 2 ≤ 2 * (R : ℝ) ^ 2 := by
    have h2 : (Real.sqrt 2 * (R : ℝ)) ^ 2 = 2 * (R : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num)]
    nlinarith
  have hsq_nat : m ^ 2 ≤ 2 * R ^ 2 := by exact_mod_cast hsq
  exact lt_of_le_of_ne hsq_nat (sq_ne_two_mul_sq hR m)

lemma nat_sq_mod_eight (m : ℕ) : m ^ 2 % 8 = 0 ∨ m ^ 2 % 8 = 1 ∨ m ^ 2 % 8 = 4 := by
  have h1 : m ^ 2 % 8 = (m % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
  rw [h1]
  have hlt : m % 8 < 8 := Nat.mod_lt m (by norm_num)
  interval_cases (m % 8) <;> norm_num

lemma eight_mul_sq_sub_floor_sq_ge_four {R : ℕ} (hR : 1 ≤ R) :
    ⌊Real.sqrt 8 * (R : ℝ)⌋₊ ^ 2 + 4 ≤ 8 * R ^ 2 := by
  have hlt := floor_sqrt_eight_sq_lt hR
  have hmod := nat_sq_mod_eight ⌊Real.sqrt 8 * (R : ℝ)⌋₊
  omega

lemma eight_mul_sq_sub_odd_sq_ge_seven {R s : ℕ} (hodd : s % 2 = 1) (hlt : s ^ 2 < 8 * R ^ 2) :
    s ^ 2 + 7 ≤ 8 * R ^ 2 := by
  have h1 : s ^ 2 % 8 = (s % 8) ^ 2 % 8 := by rw [Nat.pow_mod]
  have hlt8 : s % 8 < 8 := Nat.mod_lt s (by norm_num)
  have hmod1 : s ^ 2 % 8 = 1 := by
    rw [h1]
    have hodd8 : (s % 8) % 2 = 1 := by omega
    interval_cases (s % 8) <;> simp_all
  omega

lemma floor_sqrt_two_mul_eq (R : ℕ) :
    ⌊Real.sqrt 2 * (R : ℝ)⌋₊ = ⌊Real.sqrt 8 * (R : ℝ)⌋₊ / 2 := by
  have hx : 0 ≤ Real.sqrt 2 * (R : ℝ) := by positivity
  set x := Real.sqrt 2 * (R : ℝ)
  have h8 : Real.sqrt 8 * (R : ℝ) = 2 * x := by
    simp only [x, sqrt_eight_eq]; ring
  rw [h8]
  set k := ⌊x⌋₊
  have hk1 : (k : ℝ) ≤ x := Nat.floor_le hx
  have hk2 : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have h2k1 : (2 * k : ℕ) ≤ ⌊2 * x⌋₊ :=
    Nat.le_floor (by push_cast; linarith)
  have h2k2 : ⌊2 * x⌋₊ < 2 * k + 2 :=
    (Nat.floor_lt (by positivity)).2 (by push_cast; linarith)
  omega

lemma nat_ceil_div_two (m : ℕ) : ⌈(m : ℝ) / 2⌉₊ = (m + 1) / 2 := by
  apply le_antisymm
  · exact Nat.ceil_le.2 (by
      have : (m : ℝ) ≤ 2 * ((m + 1) / 2 : ℕ) := by exact_mod_cast (show m ≤ 2 * ((m + 1) / 2) by omega)
      linarith)
  · by_contra! h
    have hlt : ⌈(m : ℝ) / 2⌉₊ + 1 ≤ (m + 1) / 2 := h
    have h1 : (m : ℝ) / 2 ≤ (⌈(m : ℝ) / 2⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : 2 * (⌈(m : ℝ) / 2⌉₊ : ℕ) + 2 ≤ m + 1 := by omega
    have h2' : 2 * (⌈(m : ℝ) / 2⌉₊ : ℝ) + 2 ≤ (m : ℝ) + 1 := by exact_mod_cast h2
    linarith

lemma floor_sqrt_eight_lt_real {R : ℕ} (hR : 1 ≤ R) :
    (⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℝ) < Real.sqrt 8 * (R : ℝ) := by
  have hlt := floor_sqrt_eight_sq_lt hR
  have hlt' : ((⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℝ)) ^ 2 < (Real.sqrt 8 * (R : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact_mod_cast hlt
  nlinarith [mul_nonneg (Real.sqrt_nonneg 8) (Nat.cast_nonneg (α := ℝ) R),
    Nat.cast_nonneg (α := ℝ) ⌊Real.sqrt 8 * (R : ℝ)⌋₊]

lemma floor_sqrt_two_lt_real {R : ℕ} (hR : 1 ≤ R) :
    (⌊Real.sqrt 2 * (R : ℝ)⌋₊ : ℝ) < Real.sqrt 2 * (R : ℝ) := by
  have hlt := floor_sqrt_two_sq_lt hR
  have hlt' : ((⌊Real.sqrt 2 * (R : ℝ)⌋₊ : ℝ)) ^ 2 < (Real.sqrt 2 * (R : ℝ)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num)]
    exact_mod_cast hlt
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (Nat.cast_nonneg (α := ℝ) R),
    Nat.cast_nonneg (α := ℝ) ⌊Real.sqrt 2 * (R : ℝ)⌋₊]

lemma round_sqrt_two_mul_eq {R : ℕ} (hR : 1 ≤ R) :
    round (Real.sqrt 2 * (R : ℝ)) = (((⌊Real.sqrt 8 * (R : ℝ)⌋₊ + 1) / 2 : ℕ) : ℤ) := by
  set m := ⌊Real.sqrt 8 * (R : ℝ)⌋₊
  have hm1 : (m : ℝ) < Real.sqrt 8 * (R : ℝ) := floor_sqrt_eight_lt_real hR
  have hm2 : Real.sqrt 8 * (R : ℝ) < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have h8 : Real.sqrt 8 * (R : ℝ) = 2 * (Real.sqrt 2 * (R : ℝ)) := by
    rw [sqrt_eight_eq]; ring
  rw [h8] at hm1 hm2
  rw [round_eq]
  apply Int.floor_eq_iff.2
  set n : ℕ := (m + 1) / 2
  have hb1 : (2 * n : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast (show 2 * n ≤ m + 1 by omega)
  have hb2 : (m : ℝ) ≤ (2 * n : ℝ) := by exact_mod_cast (show m ≤ 2 * n by omega)
  constructor <;> push_cast <;> linarith

lemma floor_sqrt_eight_mul_lt_three_mul {R : ℕ} (hR : 1 ≤ R) :
    ⌊Real.sqrt 8 * (R : ℝ)⌋₊ < 3 * R := by
  have hlt := floor_sqrt_eight_sq_lt hR
  nlinarith

lemma floor_sqrt_two_mul_lt_two_mul {R : ℕ} (hR : 1 ≤ R) :
    ⌊Real.sqrt 2 * (R : ℝ)⌋₊ < 2 * R := by
  rw [floor_sqrt_two_mul_eq]
  have := floor_sqrt_eight_mul_lt_three_mul hR
  omega

end Arithmetic

section DiscreteConcavity

/-- The shifted nonnegative integer grid inside squared radius `R2`. -/
def gridQuarter (γx γy R2 : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ i j : ℕ, p = ((i : ℝ) + γx, (j : ℝ) + γy) ∧
    ((i : ℝ) + γx) ^ 2 + ((j : ℝ) + γy) ^ 2 ≤ R2}

/-- Scaling both coordinates by a positive constant preserves the number of maximal points. -/
lemma ncard_maximal_scale {c : ℝ} (hc : 0 < c) (S : Set (ℝ × ℝ)) :
    {p | Maximal (· ∈ (fun q : ℝ × ℝ => (c * q.1, c * q.2)) '' S) p}.ncard =
      {p | Maximal (· ∈ S) p}.ncard := by
  let f : ℝ × ℝ → ℝ × ℝ := fun q => (c * q.1, c * q.2)
  have hfinj : Function.Injective f := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ h
    simp only [f, Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hc.ne' h.1) (mul_left_cancel₀ hc.ne' h.2)
  have hfle : ∀ p q : ℝ × ℝ, f p ≤ f q ↔ p ≤ q := fun p q => by
    simp only [f, Prod.le_def, mul_le_mul_iff_right₀ hc]
  have himg : {p | Maximal (· ∈ f '' S) p} = f '' {p | Maximal (· ∈ S) p} := by
    ext p
    constructor
    · rintro ⟨⟨q, hqS, rfl⟩, hmax⟩
      refine ⟨q, ⟨hqS, fun r hrS hqr => ?_⟩, rfl⟩
      exact (hfle r q).1 (hmax ⟨r, hrS, rfl⟩ ((hfle q r).2 hqr))
    · rintro ⟨q, ⟨hqS, hmax⟩, rfl⟩
      refine ⟨⟨q, hqS, rfl⟩, ?_⟩
      rintro _ ⟨r, hrS, rfl⟩ hqr
      exact (hfle r q).2 (hmax hrS ((hfle q r).1 hqr))
  rw [himg, Set.ncard_image_of_injective _ hfinj]

/-- Combinatorial identity for an antitone sequence `h` on `{0, ..., Lx}` with no repeat
after any drop of at least 2. -/
private lemma card_image_add_repeats_eq (h : ℕ → ℕ) (Lx : ℕ)
    (hanti : ∀ i j, i ≤ j → j ≤ Lx → h j ≤ h i) :
    ((Finset.range (Lx + 1)).image h).card +
      ((Finset.range Lx).filter (fun i => h i = h (i + 1))).card = Lx + 1 := by
  induction Lx with
  | zero => simp
  | succ n ih =>
    have hanti' : ∀ i j, i ≤ j → j ≤ n → h j ≤ h i := fun i j hij hjn =>
      hanti i j hij (by omega)
    have ih' := ih hanti'
    rw [Finset.range_add_one (n := n + 1), Finset.image_insert]
    conv_lhs => arg 2; rw [Finset.range_add_one, Finset.filter_insert]
    by_cases heq : h n = h (n + 1)
    · have hmem : h (n + 1) ∈ (Finset.range (n + 1)).image h :=
        Finset.mem_image.2 ⟨n, Finset.mem_range.2 (Nat.lt_succ_self n), heq⟩
      rw [Finset.insert_eq_of_mem hmem, if_pos heq, Finset.card_insert_of_notMem]
      · omega
      · simp
    · have hlt : h (n + 1) < h n :=
        lt_of_le_of_ne (hanti n (n + 1) (Nat.le_succ n) le_rfl) (Ne.symm heq)
      have hnotmem : h (n + 1) ∉ (Finset.range (n + 1)).image h := by
        intro hm
        obtain ⟨k, hk, hkh⟩ := Finset.mem_image.1 hm
        have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
        have := hanti k n hkn (Nat.le_succ n)
        omega
      rw [Finset.card_insert_of_notMem hnotmem, if_neg heq]
      omega

private lemma prefix_sum_eq (h : ℕ → ℕ) (n : ℕ)
    (hanti : ∀ i, i < n → h (i + 1) ≤ h i)
    (hstep : ∀ i, i < n → h i ≤ h (i + 1) + 1) :
    n + h n = h 0 + ((Finset.range n).filter (fun i => h i = h (i + 1))).card := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ih' := ih (fun i hi => hanti i (by omega)) (fun i hi => hstep i (by omega))
    have ha := hanti k (Nat.lt_succ_self k)
    have hs := hstep k (Nat.lt_succ_self k)
    rw [Finset.range_add_one, Finset.filter_insert]
    by_cases heq : h k = h (k + 1)
    · rw [if_pos heq, Finset.card_insert_of_notMem (by simp)]
      omega
    · rw [if_neg heq]
      omega

private lemma max_index_add_eq (h : ℕ → ℕ) (Lx M : ℕ)
    (hanti : ∀ i j, i ≤ j → j ≤ Lx → h j ≤ h i)
    (hconc : ∀ i k, i < k → k + 1 ≤ Lx → h (i + 1) + 2 ≤ h i → h (k + 1) < h k)
    (hM_le : ∀ i, i ≤ Lx → i + h i ≤ M)
    (hM_att : ∃ i, i ≤ Lx ∧ i + h i = M) :
    M = h 0 + ((Finset.range Lx).filter (fun i => h i = h (i + 1))).card := by
  classical
  set S := (Finset.range Lx).filter (fun i => h (i + 1) + 2 ≤ h i)
  by_cases hS : S.Nonempty
  · set k₀ := S.min' hS
    have hk₀_mem : k₀ ∈ S := Finset.min'_mem S hS
    have hk₀_lt : k₀ < Lx := Finset.mem_range.1 (Finset.mem_filter.1 hk₀_mem).1
    have hk₀_drop : h (k₀ + 1) + 2 ≤ h k₀ := (Finset.mem_filter.1 hk₀_mem).2
    have hstep_lt : ∀ i, i < k₀ → h i ≤ h (i + 1) + 1 := by
      intro i hi
      by_contra! hbig
      have himem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hbig⟩
      have := Finset.min'_le S i himem
      omega
    have hanti_lt : ∀ i, i < k₀ → h (i + 1) ≤ h i := fun i hi =>
      hanti i (i + 1) (Nat.le_succ i) (by omega)
    have hk₀_val : k₀ + h k₀ =
        h 0 + ((Finset.range k₀).filter (fun i => h i = h (i + 1))).card :=
      prefix_sum_eq h k₀ hanti_lt hstep_lt
    have hrep_eq : (Finset.range Lx).filter (fun i => h i = h (i + 1)) =
        (Finset.range k₀).filter (fun i => h i = h (i + 1)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hi, heq⟩
        refine ⟨?_, heq⟩
        by_contra! hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · omega
        · have := hconc k₀ i hgt (by omega) hk₀_drop
          omega
      · rintro ⟨hi, heq⟩
        exact ⟨by omega, heq⟩
    have hle_k₀ : ∀ n, n ≤ Lx → n + h n ≤ k₀ + h k₀ := by
      intro n hn
      rcases le_or_gt n k₀ with hnk | hkn
      · have hn_val := prefix_sum_eq h n
          (fun i hi => hanti_lt i (by omega)) (fun i hi => hstep_lt i (by omega))
        have hsub : (Finset.range n).filter (fun i => h i = h (i + 1)) ⊆
            (Finset.range k₀).filter (fun i => h i = h (i + 1)) :=
          Finset.filter_subset_filter _ (Finset.range_mono hnk)
        have hcard := Finset.card_le_card hsub
        omega
      · -- induction from k₀ + 1 to n
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show k₀ + 1 ≤ n by omega)
        induction d with
        | zero => simp only [add_zero]; omega
        | succ d ihd =>
          have hprev := ihd (by omega) (by omega)
          have hstrict := hconc k₀ (k₀ + 1 + d) (by omega) (by omega) hk₀_drop
          have : k₀ + 1 + (d + 1) = (k₀ + 1 + d) + 1 := by omega
          rw [this]
          omega
    rw [hrep_eq, ← hk₀_val]
    obtain ⟨i₀, hi₀, hM_eq⟩ := hM_att
    exact le_antisymm (hM_eq ▸ hle_k₀ i₀ hi₀) (hM_le k₀ (by omega))
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    have hstep_all : ∀ i, i < Lx → h i ≤ h (i + 1) + 1 := by
      intro i hi
      by_contra! hbig
      have himem : i ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hbig⟩
      rw [hS] at himem
      exact Finset.notMem_empty i himem
    have hanti_all : ∀ i, i < Lx → h (i + 1) ≤ h i := fun i hi =>
      hanti i (i + 1) (Nat.le_succ i) (by omega)
    have hLx_val := prefix_sum_eq h Lx hanti_all hstep_all
    have hle_Lx : ∀ n, n ≤ Lx → n + h n ≤ Lx + h Lx := by
      intro n hn
      have hn_val := prefix_sum_eq h n
        (fun i hi => hanti_all i (by omega)) (fun i hi => hstep_all i (by omega))
      have hsub : (Finset.range n).filter (fun i => h i = h (i + 1)) ⊆
          (Finset.range Lx).filter (fun i => h i = h (i + 1)) :=
        Finset.filter_subset_filter _ (Finset.range_mono hn)
      have hcard := Finset.card_le_card hsub
      omega
    rw [← hLx_val]
    obtain ⟨i₀, hi₀, hM_eq⟩ := hM_att
    exact le_antisymm (hM_eq ▸ hle_Lx i₀ hi₀) (hM_le Lx le_rfl)

/-- General discrete concavity theorem: the number of maximal points of `gridQuarter γx γy R2`
equals `Lx + Ly + 1 - M`, where `Lx, Ly` are the axis intercepts and `M` is the maximum of `i + j`
over occupied grid points. -/
theorem ncard_maximal_gridQuarter {γx γy R2 : ℝ} {Lx Ly M : ℕ}
    (hγx : 0 ≤ γx) (hγy : 0 ≤ γy)
    (hx_in : ((Lx : ℝ) + γx) ^ 2 + γy ^ 2 ≤ R2)
    (hx_out : R2 < ((Lx + 1 : ℕ) + γx) ^ 2 + γy ^ 2)
    (hy_in : γx ^ 2 + ((Ly : ℝ) + γy) ^ 2 ≤ R2)
    (hy_out : R2 < γx ^ 2 + ((Ly + 1 : ℕ) + γy) ^ 2)
    (hM_le : ∀ i j : ℕ, ((i : ℝ) + γx) ^ 2 + ((j : ℝ) + γy) ^ 2 ≤ R2 → i + j ≤ M)
    (hM_att : ∃ i j : ℕ, ((i : ℝ) + γx) ^ 2 + ((j : ℝ) + γy) ^ 2 ≤ R2 ∧ i + j = M) :
    {p | Maximal (· ∈ gridQuarter γx γy R2) p}.ncard = Lx + Ly + 1 - M := by
  classical
  have hi_le : ∀ i j : ℕ, ((i : ℝ) + γx) ^ 2 + ((j : ℝ) + γy) ^ 2 ≤ R2 → i ≤ Lx := by
    intro i j hij
    by_contra! hgt
    have h1 : ((Lx + 1 : ℕ) : ℝ) + γx ≤ (i : ℝ) + γx := by
      have : (Lx + 1 : ℕ) ≤ i := hgt
      exact_mod_cast (by linarith [show ((Lx + 1 : ℕ) : ℝ) ≤ (i : ℝ) by exact_mod_cast this] : _)
    have h2 : γy ≤ (j : ℝ) + γy := by linarith [Nat.cast_nonneg (α := ℝ) j]
    nlinarith
  have hj_le : ∀ i j : ℕ, ((i : ℝ) + γx) ^ 2 + ((j : ℝ) + γy) ^ 2 ≤ R2 → j ≤ Ly := by
    intro i j hij
    by_contra! hgt
    have h1 : γx ≤ (i : ℝ) + γx := by linarith [Nat.cast_nonneg (α := ℝ) i]
    have h2 : ((Ly + 1 : ℕ) : ℝ) + γy ≤ (j : ℝ) + γy := by
      have : (Ly + 1 : ℕ) ≤ j := hgt
      linarith [show ((Ly + 1 : ℕ) : ℝ) ≤ (j : ℝ) by exact_mod_cast this]
    nlinarith
  let S : ℕ → Finset ℕ := fun i =>
    (Finset.range (Ly + 1)).filter (fun j => ((i : ℝ) + γx) ^ 2 + ((j : ℝ) + γy) ^ 2 ≤ R2)
  have hS_ne : ∀ i, i ≤ Lx → (S i).Nonempty := fun i hi => by
    refine ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ Ly), ?_⟩⟩
    have hi' : (i : ℝ) ≤ Lx := by exact_mod_cast hi
    simp only [Nat.cast_zero, zero_add]
    nlinarith
  let h : ℕ → ℕ := fun i => if hi : i ≤ Lx then (S i).max' (hS_ne i hi) else 0
  have hh_mem : ∀ i, i ≤ Lx → ((i : ℝ) + γx) ^ 2 + ((h i : ℝ) + γy) ^ 2 ≤ R2 := fun i hi => by
    simp only [h, dif_pos hi]
    exact (Finset.mem_filter.1 (Finset.max'_mem (S i) (hS_ne i hi))).2
  have hh_le : ∀ (i j : ℕ), i ≤ Lx → ((i : ℝ) + γx) ^ 2 + ((j : ℝ) + γy) ^ 2 ≤ R2 → j ≤ h i := by
    intro i j hi hij
    simp only [h, dif_pos hi]
    exact Finset.le_max' (S i) j (Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (hj_le i j hij)), hij⟩)
  have hh_gt : ∀ (i j : ℕ), i ≤ Lx → h i < j → R2 < ((i : ℝ) + γx) ^ 2 + ((j : ℝ) + γy) ^ 2 := by
    intro i j hi hlt
    by_contra! hle
    exact absurd (hh_le i j hi hle) (not_le.2 hlt)
  have hh_zero : h 0 = Ly := by
    apply le_antisymm
    · exact hj_le 0 (h 0) (hh_mem 0 (Nat.zero_le Lx))
    · exact hh_le 0 Ly (Nat.zero_le Lx) (by simpa using hy_in)
  have hh_anti : ∀ i₁ i₂, i₁ ≤ i₂ → i₂ ≤ Lx → h i₂ ≤ h i₁ := by
    intro i₁ i₂ h12 h2
    have hmem2 := hh_mem i₂ h2
    have h12' : (i₁ : ℝ) ≤ (i₂ : ℝ) := by exact_mod_cast h12
    have hi1 : (0 : ℝ) ≤ (i₁ : ℝ) + γx := by linarith [Nat.cast_nonneg (α := ℝ) i₁, hγx]
    have hsq : ((i₁ : ℝ) + γx) ^ 2 ≤ ((i₂ : ℝ) + γx) ^ 2 := by nlinarith only [h12', hi1]
    exact hh_le i₁ (h i₂) (le_trans h12 h2) (by linarith only [hmem2, hsq])
  have hh_conc : ∀ i k, i < k → k + 1 ≤ Lx → h (i + 1) + 2 ≤ h i → h (k + 1) < h k := by
    intro i k hik hk1 hdrop
    have hi_le_Lx : i ≤ Lx := by omega
    have hi1_le_Lx : i + 1 ≤ Lx := by omega
    have hk_le_Lx : k ≤ Lx := by omega
    have hm1 := hh_mem i hi_le_Lx
    have hm2 := hh_gt (i + 1) (h i - 1) hi1_le_Lx (by omega)
    have hhi_sub : ((h i - 1 : ℕ) : ℝ) = (h i : ℝ) - 1 := by
      have : 1 ≤ h i := by omega
      rw [Nat.cast_sub this]; simp
    rw [hhi_sub] at hm2
    have hdiff1 : (((i + 1 : ℕ) : ℝ) + γx) ^ 2 + (((h i : ℝ) - 1) + γy) ^ 2 -
        (((i : ℝ) + γx) ^ 2 + ((h i : ℝ) + γy) ^ 2) =
        2 * (((i : ℝ) + 1 + γx) - ((h i : ℝ) + γy)) := by push_cast; ring
    have hdiag : (h i : ℝ) + γy < (i : ℝ) + 1 + γx := by linarith only [hm1, hm2, hdiff1]
    have hhk_le : (h k : ℝ) ≤ (h i : ℝ) := by exact_mod_cast hh_anti i k hik.le hk_le_Lx
    have hik' : (i : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hik
    have hlt_diag : (h k : ℝ) + γy < (k : ℝ) + γx := by linarith only [hdiag, hhk_le, hik']
    have hm3 := hh_gt k (h k + 1) hk_le_Lx (Nat.lt_succ_self (h k))
    have hdiff2 : (((k + 1 : ℕ) : ℝ) + γx) ^ 2 + ((h k : ℝ) + γy) ^ 2 -
        (((k : ℝ) + γx) ^ 2 + (((h k + 1 : ℕ) : ℝ) + γy) ^ 2) =
        2 * (((k : ℝ) + γx) - ((h k : ℝ) + γy)) := by push_cast; ring
    have hm4 : R2 < ((k + 1 : ℕ) + γx) ^ 2 + ((h k : ℝ) + γy) ^ 2 := by
      linarith only [hm3, hdiff2, hlt_diag]
    by_contra! hge
    have hm5 := hh_mem (k + 1) hk1
    have hge' : (h k : ℝ) ≤ (h (k + 1) : ℝ) := by exact_mod_cast hge
    have hy0 : (0 : ℝ) ≤ (h k : ℝ) + γy := by linarith [Nat.cast_nonneg (α := ℝ) (h k), hγy]
    have hsq_le : ((h k : ℝ) + γy) ^ 2 ≤ ((h (k + 1) : ℝ) + γy) ^ 2 := by
      nlinarith only [hge', hy0]
    linarith only [hm4, hm5, hsq_le]
  -- Relate M to max of i + h i
  have hM_le_h : ∀ i, i ≤ Lx → i + h i ≤ M := fun i hi => hM_le i (h i) (hh_mem i hi)
  have hM_att_h : ∃ i, i ≤ Lx ∧ i + h i = M := by
    obtain ⟨i, j, hij, hsum⟩ := hM_att
    have hi := hi_le i j hij
    have hj := hh_le i j hi hij
    have hle := hM_le_h i hi
    exact ⟨i, hi, by omega⟩
  have hM_eq : M = Ly + ((Finset.range Lx).filter (fun i => h i = h (i + 1))).card := by
    rw [← hh_zero]
    exact max_index_add_eq h Lx M hh_anti hh_conc hM_le_h hM_att_h
  have hcard_eq : ((Finset.range (Lx + 1)).image h).card = Lx + Ly + 1 - M := by
    have h1 := card_image_add_repeats_eq h Lx hh_anti
    omega
  -- Biject maximal points of `gridQuarter γx γy R2` with `(Finset.range (Lx + 1)).image h`
  have hbij : {p | Maximal (· ∈ gridQuarter γx γy R2) p}.ncard =
      ((Finset.range (Lx + 1)).image h).card := by
    set C := {p | Maximal (· ∈ gridQuarter γx γy R2) p}
    let φ : ℕ → ℝ := fun j => (j : ℝ) + γy
    have hφ_inj : Function.Injective φ := fun j₁ j₂ heq => by
      dsimp only [φ] at heq
      exact_mod_cast (show (j₁ : ℝ) = (j₂ : ℝ) by linarith)
    have hImg : Prod.snd '' C = φ '' (((Finset.range (Lx + 1)).image h : Finset ℕ) : Set ℕ) := by
      ext y
      constructor
      · rintro ⟨p, hp, rfl⟩
        obtain ⟨i, j, hp_eq, hij⟩ := hp.prop
        have hi := hi_le i j hij
        have hj_eq : j = h i := by
          apply le_antisymm (hh_le i j hi hij)
          have hmem' : ((i : ℝ) + γx, (h i : ℝ) + γy) ∈ gridQuarter γx γy R2 :=
            ⟨i, h i, rfl, hh_mem i hi⟩
          have hle' : p ≤ ((i : ℝ) + γx, (h i : ℝ) + γy) := by
            rw [hp_eq]
            exact ⟨le_rfl, by linarith [show (j : ℝ) ≤ (h i : ℝ) by exact_mod_cast hh_le i j hi hij]⟩
          have heq := hp.eq_of_le hmem' hle'
          have h2 := congrArg Prod.snd heq
          rw [hp_eq] at h2
          exact le_of_eq (by exact_mod_cast (show (h i : ℝ) = (j : ℝ) by linarith))
        refine ⟨h i, ?_, ?_⟩
        · exact Finset.mem_coe.2 (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (Nat.lt_succ_of_le hi), rfl⟩)
        · rw [hp_eq, hj_eq]
      · rintro ⟨y₀, hy₀, rfl⟩
        rw [Finset.mem_coe, Finset.mem_image] at hy₀
        obtain ⟨i₀, hi₀, rfl⟩ := hy₀
        let T := (Finset.range (Lx + 1)).filter (fun i => h i = h i₀)
        have hT_ne : T.Nonempty := ⟨i₀, Finset.mem_filter.2 ⟨hi₀, rfl⟩⟩
        let imax := T.max' hT_ne
        have himax_mem : imax ∈ T := Finset.max'_mem T hT_ne
        have himax_le : imax ≤ Lx := Nat.lt_succ_iff.1 (Finset.mem_range.1 (Finset.mem_filter.1 himax_mem).1)
        have himax_h : h imax = h i₀ := (Finset.mem_filter.1 himax_mem).2
        refine ⟨((imax : ℝ) + γx, (h i₀ : ℝ) + γy), ⟨?_, ?_⟩, rfl⟩
        · exact ⟨imax, h i₀, rfl, himax_h ▸ hh_mem imax himax_le⟩
        · rintro q ⟨i', j', rfl, hi'j'⟩ ⟨h1, h2⟩
          have hi'_le : i' ≤ Lx := hi_le i' j' hi'j'
          have himax_le_i' : imax ≤ i' := by
            have : (imax : ℝ) ≤ (i' : ℝ) := by linarith
            exact_mod_cast this
          have hhi₀_le_j' : h i₀ ≤ j' := by
            have : (h i₀ : ℝ) ≤ (j' : ℝ) := by linarith
            exact_mod_cast this
          have hj'_le_hi' : j' ≤ h i' := hh_le i' j' hi'_le hi'j'
          have hhi'_le_himax : h i' ≤ h imax := hh_anti imax i' himax_le_i' hi'_le
          have hhi'_eq : h i' = h i₀ := by omega
          have hi'_mem_T : i' ∈ T :=
            Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le hi'_le), hhi'_eq⟩
          have hi'_le_imax : i' ≤ imax := Finset.le_max' T i' hi'_mem_T
          have hi'_eq : i' = imax := le_antisymm hi'_le_imax himax_le_i'
          have hj'_eq : j' = h i₀ := by omega
          rw [hi'_eq, hj'_eq]
    have hsnd_inj : Set.InjOn Prod.snd C := by
      intro p hp q hq heq
      rcases le_total p.1 q.1 with h1 | h1
      · exact hp.eq_of_le hq.prop ⟨h1, heq.le⟩
      · exact (hq.eq_of_le hp.prop ⟨h1, heq.ge⟩).symm
    rw [← hsnd_inj.ncard_image, hImg, Set.ncard_image_of_injective _ hφ_inj,
      Set.ncard_coe_finset]
  rw [hbij, hcard_eq]

end DiscreteConcavity

end LatticeDisk
