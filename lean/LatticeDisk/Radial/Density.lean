import LatticeDisk.Radial.Nongeneric
import Mathlib.Topology.Instances.AddCircle.DenseSubgroup

/-!
# Density of the qualifying radii in `thm:radial-nongeneric`(a)(i)

For irrational `θ`, `⌊n θ⌋` is odd for a set of `n` of natural density `1/2`. The proof is elementary:
pick `h` with `h θ` very close to an odd integer. Then `⌊n θ⌋` and `⌊(n + h) θ⌋` have opposite
parities unless `n θ` is very close to an integer, and such `n` are far apart.
-/

namespace LatticeDisk.Radial

open Filter Finset

variable {θ : ℝ}

/-- The first `K` multiples of an irrational number stay away from the integers. -/
lemma exists_gap (hθ : Irrational θ) (K : ℕ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 / 4 ∧ ∀ j : ℕ, 1 ≤ j → j ≤ K → ∀ z : ℤ, 2 * η ≤ |j * θ - z| := by
  induction K with
  | zero => exact ⟨1 / 4, by norm_num, le_rfl, fun j h1 h2 => by omega⟩
  | succ K ih =>
    obtain ⟨η, h0, h1, h2⟩ := ih
    have h3 : 0 < |((K + 1 : ℕ) : ℝ) * θ - round (((K + 1 : ℕ) : ℝ) * θ)| := by
      rw [abs_pos, sub_ne_zero]
      exact (hθ.natCast_mul (Nat.succ_ne_zero K)).ne_int _
    refine ⟨min η (|((K + 1 : ℕ) : ℝ) * θ - round (((K + 1 : ℕ) : ℝ) * θ)| / 2),
      lt_min h0 (by linarith), (min_le_left _ _).trans h1, fun j hj1 hj2 z => ?_⟩
    rcases Nat.lt_or_ge K j with h | h
    · obtain rfl : j = K + 1 := by omega
      have := round_le (((K + 1 : ℕ) : ℝ) * θ) z
      have := min_le_right η (|((K + 1 : ℕ) : ℝ) * θ - round (((K + 1 : ℕ) : ℝ) * θ)| / 2)
      linarith
    · have := h2 j hj1 h z
      have := min_le_left η (|((K + 1 : ℕ) : ℝ) * θ - round (((K + 1 : ℕ) : ℝ) * θ)| / 2)
      linarith

/-- Some multiple of an irrational number is very close to an odd integer. -/
lemma exists_near_odd (hθ : Irrational θ) {η : ℝ} (hη : 0 < η) :
    ∃ (h : ℕ) (z : ℤ), Odd z ∧ |h * θ - z| < η := by
  have hd : Dense (AddSubgroup.closure {θ, 2} : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.2 (by exact_mod_cast hθ.div_natCast (m := 2) (by norm_num))
  obtain ⟨y, hy, hy2⟩ := hd.exists_dist_lt 1 hη
  obtain ⟨m, k, rfl⟩ := AddSubgroup.mem_closure_pair.1 hy
  rw [Real.dist_eq] at hy2
  simp only [zsmul_eq_mul] at hy2
  rcases le_total 0 m with hm | hm
  · obtain ⟨h, rfl⟩ := Int.eq_ofNat_of_zero_le hm
    refine ⟨h, 1 - 2 * k, by rw [Int.odd_iff]; omega, ?_⟩
    rw [← abs_neg]
    push_cast at hy2 ⊢
    convert hy2 using 2; ring
  · obtain ⟨h, hh⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 hm)
    obtain rfl : m = -h := by omega
    refine ⟨h, 2 * k - 1, by rw [Int.odd_iff]; omega, ?_⟩
    push_cast at hy2 ⊢
    convert hy2 using 2; ring

lemma odd_floor_shift {t t' η : ℝ} {z : ℤ} (hz : Odd z) (h1 : |t' - t - z| < η)
    (h2 : η ≤ |t - round t|) : Odd ⌊t'⌋ ↔ ¬ Odd ⌊t⌋ := by
  have h3 := h2.trans (round_le t ⌊t⌋)
  have h4 := h2.trans (round_le t (⌊t⌋ + 1))
  have h5 := Int.floor_le t
  have h6 := Int.lt_floor_add_one t
  rw [abs_of_nonneg (by linarith)] at h3
  push_cast at h4
  rw [abs_of_neg (by linarith)] at h4
  obtain ⟨h7, h8⟩ := abs_lt.1 h1
  have h9 : ⌊t'⌋ = ⌊t⌋ + z := by
    rw [Int.floor_eq_iff]; push_cast
    constructor <;> linarith
  rw [h9, Int.odd_add]
  simp [Int.not_even_iff_odd.2 hz]

/-- The error bound behind the density. -/
lemma parity_count (hθ : Irrational θ) {K : ℕ} (hK : 1 ≤ K) : ∃ h : ℕ, ∀ N : ℕ,
    |2 * (((Icc 1 N).filter fun n : ℕ => Odd ⌊(n : ℝ) * θ⌋).card : ℝ) - N| ≤ N / K + 1 + h := by
  classical
  obtain ⟨η, h0, -, h2⟩ := exists_gap hθ K
  obtain ⟨h, z, hz, hh⟩ := exists_near_odd hθ h0
  refine ⟨h, fun N => ?_⟩
  set p : ℕ → ℝ := fun n => if Odd ⌊(n : ℝ) * θ⌋ then 1 else 0 with hp
  have p01 : ∀ n, 0 ≤ p n ∧ p n ≤ 1 := fun n => by simp only [hp]; split_ifs <;> norm_num
  set bad := (Icc 1 N).filter fun n : ℕ => |(n : ℝ) * θ - round ((n : ℝ) * θ)| < η with hbad
  have hcard : ((Icc 1 N).filter fun n : ℕ => Odd ⌊(n : ℝ) * θ⌋).card = ∑ n ∈ Icc 1 N, p n := by
    simp [hp]
  -- bad indices are more than `K` apart
  have hbc : (bad.card : ℝ) ≤ N / K + 1 := by
    have h3 : bad.card ≤ (range (N / K + 1)).card := by
      refine card_le_card_of_injOn (fun n => n / K) (fun n hn => ?_) ?_
      · have hn' := (mem_Icc.1 (mem_filter.1 hn).1).2
        simpa using Nat.lt_succ_of_le (Nat.div_le_div_right (c := K) hn')
      · have key : ∀ n ∈ bad, ∀ n' ∈ bad, n < n' → n / K ≠ n' / K := by
          intro n hn n' hn' hlt he
          have e1 := (mem_filter.1 hn).2
          have e2 := (mem_filter.1 hn').2
          have e3 : n' - n ≤ K := by
            have a1 := Nat.div_add_mod n K
            have a2 := Nat.div_add_mod n' K
            have a3 := Nat.mod_lt n' hK
            rw [he] at a1
            omega
          have e4 := h2 (n' - n) (by omega) e3
            (round ((n' : ℝ) * θ) - round ((n : ℝ) * θ))
          rw [Nat.cast_sub hlt.le] at e4
          push_cast at e4
          have e5 := abs_sub ((n' : ℝ) * θ - round ((n' : ℝ) * θ)) ((n : ℝ) * θ - round ((n : ℝ) * θ))
          have e6 : ((n' : ℝ) - n) * θ - ((round ((n' : ℝ) * θ) : ℝ) - round ((n : ℝ) * θ)) =
            ((n' : ℝ) * θ - round ((n' : ℝ) * θ)) - ((n : ℝ) * θ - round ((n : ℝ) * θ)) := by ring
          rw [e6] at e4
          linarith
        intro n hn n' hn' he
        rcases lt_trichotomy n n' with hlt | hlt | hlt
        · exact absurd he (key n hn n' hn' hlt)
        · exact hlt
        · exact absurd he.symm (key n' hn' n hn hlt)
    rw [card_range] at h3
    calc (bad.card : ℝ) ≤ ((N / K + 1 : ℕ) : ℝ) := by exact_mod_cast h3
      _ ≤ N / K + 1 := by push_cast; linarith [Nat.cast_div_le (α := ℝ) (m := N) (n := K)]
  -- pairing `n` with `n + h`
  have hpair : |∑ n ∈ Icc 1 N, (p n + p (n + h) - 1)| ≤ bad.card := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [hbad, card_filter]
    push_cast
    refine sum_le_sum fun n _ => ?_
    split_ifs with hb
    · have := p01 n
      have := p01 (n + h)
      rw [abs_le]; constructor <;> linarith
    · have := odd_floor_shift (t := (n : ℝ) * θ) (t' := ((n + h : ℕ) : ℝ) * θ) hz
        (by push_cast; convert hh using 2; ring) (not_lt.1 hb)
      simp only [hp, this]
      split_ifs <;> simp_all
  have hshift : |∑ n ∈ Icc 1 N, p (n + h) - ∑ n ∈ Icc 1 N, p n| ≤ h := by
    clear hpair hbc hcard
    clear_value bad
    clear hbad hh
    induction h with
    | zero => simp
    | succ h ih =>
      have e : ∑ n ∈ Icc 1 N, p (n + (h + 1)) - ∑ n ∈ Icc 1 N, p (n + h) =
          p (N + 1 + h) - p (1 + h) := by
        rw [← sum_sub_distrib]
        clear ih
        induction N with
        | zero => simp
        | succ N ihN =>
          rw [sum_Icc_succ_top (by omega), ihN, show N + 1 + (h + 1) = N + 1 + 1 + h by ring]
          ring
      have := p01 (N + 1 + h)
      have := p01 (1 + h)
      rw [abs_le] at ih ⊢
      push_cast
      constructor <;> linarith [ih.1, ih.2]
  rw [sum_sub_distrib, sum_add_distrib] at hpair
  simp only [sum_const, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul, mul_one] at hpair
  rw [hcard]
  rw [abs_le] at *
  constructor <;> linarith [hpair.1, hpair.2, hshift.1, hshift.2]

/-- For irrational `θ`, the `n ≥ 1` with `⌊n θ⌋` odd have natural density `1/2`. -/
theorem parity_density (hθ : Irrational θ) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter fun n : ℕ => Odd ⌊(n : ℝ) * θ⌋).card : ℝ) / N)
      atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / ε)
  have hK0 : (0 : ℝ) < K := (by positivity : 0 < 1 / ε).trans hK
  obtain ⟨h, hh⟩ := parity_count hθ (K := K) (by exact_mod_cast hK0)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((1 + h) / ε)
  refine ⟨N₀, fun N hN => ?_⟩
  have h1 : (1 + h) / ε < N := hN₀.trans_le (by exact_mod_cast hN)
  have hN0 : (0 : ℝ) < N := (by positivity : (0 : ℝ) < (1 + h) / ε).trans h1
  rw [div_lt_iff₀ hε] at h1 hK
  have h2 := hh N
  have h3 : (N : ℝ) / K < N * ε := by
    rw [div_lt_iff₀ hK0]; nlinarith
  rw [Real.dist_eq, show ∀ x : ℝ, x / N - 1 / 2 = (2 * x - N) / (2 * N) from fun x => by
    field_simp, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * N), div_lt_iff₀ (by positivity)]
  linarith

/-- **Theorem `thm:radial-nongeneric`(a)(i), density.** The integer radii `R ≥ 1` with
`s² + (s + 1)² ≤ R² < 2 (s + 1)²` (equivalently `⌊√2 R⌋` odd, `qualifying_iff`) have natural
density `1/2`. -/
theorem qualifying_density :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter fun R : ℕ =>
      sIdx R ^ 2 + (sIdx R + 1) ^ 2 ≤ R ^ 2 ∧ R ^ 2 < 2 * (sIdx R + 1) ^ 2).card : ℝ) / N)
      atTop (nhds (1 / 2)) := by
  have h : ∀ R : ℕ, (sIdx R ^ 2 + (sIdx R + 1) ^ 2 ≤ R ^ 2 ∧ R ^ 2 < 2 * (sIdx R + 1) ^ 2) ↔
      Odd ⌊(R : ℝ) * Real.sqrt 2⌋ := fun R => by
    rw [qualifying_iff, mul_comm (R : ℝ),
      ← Int.natCast_floor_eq_floor (by positivity)]
    norm_cast
  simp_rw [h]
  exact parity_density irrational_sqrt_two

end LatticeDisk.Radial
