import LatticeDisk.Extremes.SpecialCentres

/-!
# Boundary-pixel equivalence (`rem:boundary-equiv`) and the `R = 1000` changed-entries count

Proves:
- `rem:boundary-equiv`:
  - The 4-boundary pixel count of `D_R(0, 0)` equals `4(2R + 1 - r) = 4⌊√2 R⌋` for every `R ≥ 1`.
  - On `[-R, R]²`, the centred matrix has nullity `⌊√2 R⌋`, and the nullity fraction tends to `1/√2`.
- The `R = 1000` changed-entries count: `D_1000(0, 0)` and `D_1000(1/4, 1/4)` differ in exactly
  `1,429` of the `4,004,001` entries of `[-1000, 1000]²` (and on all of `ℤ × ℤ`).
-/

namespace LatticeDisk

section BoundaryEquiv

/-- The set of 4-boundary lattice points of `D_R(0, 0)`: points in `support R 0 0`
having at least one 4-neighbour outside `support R 0 0`. -/
def boundaryPixels (R : ℕ) : Set (ℤ × ℤ) :=
  {p ∈ support (R : ℝ) 0 0 |
    (p.1 + 1, p.2) ∉ support (R : ℝ) 0 0 ∨
    (p.1 - 1, p.2) ∉ support (R : ℝ) 0 0 ∨
    (p.1, p.2 + 1) ∉ support (R : ℝ) 0 0 ∨
    (p.1, p.2 - 1) ∉ support (R : ℝ) 0 0}

lemma mem_support_origin_iff {R : ℕ} {i j : ℤ} :
    (i, j) ∈ support (R : ℝ) 0 0 ↔ i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 := by
  simp only [support, Set.mem_ofPred_eq, sub_zero]
  exact_mod_cast Iff.rfl

private lemma rot90_mem_boundaryPixels {R : ℕ} {p : ℤ × ℤ} :
    (-p.2, p.1) ∈ boundaryPixels R ↔ p ∈ boundaryPixels R := by
  rcases p with ⟨i, j⟩
  simp only [boundaryPixels, Set.mem_ofPred_eq, mem_support_origin_iff]
  have h1 : (-j) ^ 2 + i ^ 2 = i ^ 2 + j ^ 2 := by ring
  have h2 : (-j + 1) ^ 2 + i ^ 2 = i ^ 2 + (j - 1) ^ 2 := by ring
  have h3 : (-j - 1) ^ 2 + i ^ 2 = i ^ 2 + (j + 1) ^ 2 := by ring
  have h4 : (-j) ^ 2 + (i + 1) ^ 2 = (i + 1) ^ 2 + j ^ 2 := by ring
  have h5 : (-j) ^ 2 + (i - 1) ^ 2 = (i - 1) ^ 2 + j ^ 2 := by ring
  rw [h1, h2, h3, h4, h5]
  tauto

private lemma abs_intCast_eq_natAbs (z : ℤ) : |(z : ℝ)| = ((z.natAbs : ℤ) : ℝ) := by
  rcases Int.natAbs_eq z with h | h
  · conv_lhs => rw [h]
    simp
  · conv_lhs => rw [h]
    simp

private lemma ncard_four_quadrants {B : Set (ℤ × ℤ)} (hfin_B : B.Finite)
    (h00_not : ((0 : ℤ), (0 : ℤ)) ∉ B)
    (hrot : ∀ p : ℤ × ℤ, (-p.2, p.1) ∈ B ↔ p ∈ B) :
    B.ncard = 4 * ({p ∈ B | 0 < p.1 ∧ 0 ≤ p.2} : Set (ℤ × ℤ)).ncard := by
  classical
  set S0 : Set (ℤ × ℤ) := {p ∈ B | 0 < p.1 ∧ 0 ≤ p.2}
  set S1 : Set (ℤ × ℤ) := {p ∈ B | p.1 ≤ 0 ∧ 0 < p.2}
  set S2 : Set (ℤ × ℤ) := {p ∈ B | p.1 < 0 ∧ p.2 ≤ 0}
  set S3 : Set (ℤ × ℤ) := {p ∈ B | 0 ≤ p.1 ∧ p.2 < 0}
  have hpart : B = S0 ∪ S1 ∪ S2 ∪ S3 := by
    ext ⟨i, j⟩
    simp only [Set.mem_union, S0, S1, S2, S3, Set.mem_sep_iff]
    constructor
    · intro h
      by_cases hi : 0 < i
      · by_cases hj : 0 ≤ j
        · exact Or.inl (Or.inl (Or.inl ⟨h, hi, hj⟩))
        · exact Or.inr ⟨h, by omega, by omega⟩
      · by_cases hj : 0 < j
        · exact Or.inl (Or.inl (Or.inr ⟨h, by omega, hj⟩))
        · by_cases hi0 : i < 0
          · exact Or.inl (Or.inr ⟨h, hi0, by omega⟩)
          · by_cases hj0 : j < 0
            · exact Or.inr ⟨h, by omega, hj0⟩
            · have : i = 0 ∧ j = 0 := by omega
              rcases this with ⟨rfl, rfl⟩
              exact absurd h h00_not
    · rintro (((h | h) | h) | h) <;> exact h.1
  let rot : ℤ × ℤ → ℤ × ℤ := fun p => (-p.2, p.1)
  have hrot_inj : Function.Injective rot := fun ⟨a, b⟩ ⟨c, d⟩ h => by
    simp only [rot, Prod.mk.injEq, neg_inj] at h; exact Prod.ext h.2 h.1
  have hrot_inv : ∀ i j : ℤ, (i, j) ∈ B → (j, -i) ∈ B := fun i j h =>
    (hrot (j, -i)).1 (by simpa using h)
  have hS1 : S1 = rot '' S0 := by
    ext ⟨i, j⟩
    simp only [S1, S0, Set.mem_image, Set.mem_sep_iff, rot, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hi, hj⟩
      exact ⟨j, -i, ⟨hrot_inv i j h, hj, by omega⟩, by ring, rfl⟩
    · rintro ⟨a, b, ⟨h, ha, hb⟩, rfl, rfl⟩
      exact ⟨(hrot (a, b)).2 h, by omega, ha⟩
  have hS2 : S2 = rot '' S1 := by
    ext ⟨i, j⟩
    simp only [S2, S1, Set.mem_image, Set.mem_sep_iff, rot, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hi, hj⟩
      exact ⟨j, -i, ⟨hrot_inv i j h, hj, by omega⟩, by ring, rfl⟩
    · rintro ⟨a, b, ⟨h, ha, hb⟩, rfl, rfl⟩
      exact ⟨(hrot (a, b)).2 h, by omega, ha⟩
  have hS3 : S3 = rot '' S2 := by
    ext ⟨i, j⟩
    simp only [S3, S2, Set.mem_image, Set.mem_sep_iff, rot, Prod.exists, Prod.mk.injEq]
    constructor
    · rintro ⟨h, hi, hj⟩
      exact ⟨j, -i, ⟨hrot_inv i j h, hj, by omega⟩, by ring, rfl⟩
    · rintro ⟨a, b, ⟨h, ha, hb⟩, rfl, rfl⟩
      exact ⟨(hrot (a, b)).2 h, by omega, ha⟩
  have hfin0 : S0.Finite := hfin_B.subset fun _ h => h.1
  have hfin1 : S1.Finite := hfin_B.subset fun _ h => h.1
  have hfin2 : S2.Finite := hfin_B.subset fun _ h => h.1
  have hfin3 : S3.Finite := hfin_B.subset fun _ h => h.1
  have hc1 : S1.ncard = S0.ncard := by rw [hS1, Set.ncard_image_of_injective _ hrot_inj]
  have hc2 : S2.ncard = S0.ncard := by rw [hS2, Set.ncard_image_of_injective _ hrot_inj, hc1]
  have hc3 : S3.ncard = S0.ncard := by rw [hS3, Set.ncard_image_of_injective _ hrot_inj, hc2]
  rw [hpart]
  have hd01 : Disjoint S0 S1 := Set.disjoint_left.2 fun _ ⟨_, h0, _⟩ ⟨_, h1, _⟩ => by omega
  have hd01_2 : Disjoint (S0 ∪ S1) S2 := Set.disjoint_left.2 fun _ h01 ⟨_, h2, _⟩ => by
    rcases h01 with ⟨_, h0, _⟩ | ⟨_, _, h1⟩ <;> omega
  have hd012_3 : Disjoint (S0 ∪ S1 ∪ S2) S3 := Set.disjoint_left.2 fun _ h012 ⟨_, _, h3⟩ => by
    rcases h012 with (⟨_, _, h0⟩ | ⟨_, _, h1⟩) | ⟨_, h2, _⟩ <;> omega
  rw [Set.ncard_union_eq hd012_3 ((hfin0.union hfin1).union hfin2) hfin3,
      Set.ncard_union_eq hd01_2 (hfin0.union hfin1) hfin2,
      Set.ncard_union_eq hd01 hfin0 hfin1, hc1, hc2, hc3]
  omega

private lemma ncard_boundaryPixels_eq_four_mul {R : ℕ} (hR : 1 ≤ R)
    (hfin_B : (boundaryPixels R).Finite) :
    (boundaryPixels R).ncard =
      4 * ({p ∈ boundaryPixels R | 0 < p.1 ∧ 0 ≤ p.2} : Set (ℤ × ℤ)).ncard := by
  refine ncard_four_quadrants hfin_B ?_ (fun _ => rot90_mem_boundaryPixels)
  simp only [boundaryPixels, Set.mem_ofPred_eq, mem_support_origin_iff, not_and, not_or, not_not]
  intro _
  have hR1 : (1 : ℤ) ≤ (R : ℤ) ^ 2 := by nlinarith
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- `rem:boundary-equiv`, boundary-pixel count:
`B = 4(2R + 1 - r) = 4⌊√2 R⌋` for every integer `R ≥ 1`. -/
theorem ncard_boundaryPixels {R : ℕ} (hR : 1 ≤ R) :
    (boundaryPixels R).ncard = 4 * (2 * R + 1 - (corners (R : ℝ) 0 0).ncard) ∧
    (boundaryPixels R).ncard = 4 * ⌊Real.sqrt 2 * (R : ℝ)⌋₊ := by
  classical
  -- First show `boundaryPixels R` is finite
  have hfin_supp : (support (R : ℝ) 0 0).Finite := by
    have hbox : ((Finset.Icc (-(R : ℤ)) (R : ℤ) ×ˢ Finset.Icc (-(R : ℤ)) (R : ℤ) : Finset (ℤ × ℤ)) : Set (ℤ × ℤ)).Finite :=
      Finset.finite_toSet _
    refine hbox.subset fun p hp => ?_
    rw [mem_support_origin_iff] at hp
    simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Icc]
    constructor <;> constructor <;> nlinarith
  have hfin_B : (boundaryPixels R).Finite := hfin_supp.subset fun _ h => h.1
  -- Characterise `boundaryPixels R` in the closed first quadrant `Q1`
  set Q1 : Set (ℤ × ℤ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2}
  set E : Set (ℤ × ℤ) := {p ∈ Q1 | p ∈ support (R : ℝ) 0 0 ∧ (p.1 + 1, p.2) ∉ support (R : ℝ) 0 0}
  set N : Set (ℤ × ℤ) := {p ∈ Q1 | p ∈ support (R : ℝ) 0 0 ∧ (p.1, p.2 + 1) ∉ support (R : ℝ) 0 0}
  have hBQ1 : boundaryPixels R ∩ Q1 = E ∪ N := by
    ext ⟨i, j⟩
    simp only [Set.mem_inter_iff, boundaryPixels, Q1, E, N, Set.mem_union, Set.mem_ofPred_eq,
      mem_support_origin_iff]
    constructor
    · rintro ⟨⟨hin, hnb⟩, hi0, hj0⟩
      rcases hnb with h | h | h | h
      · exact Or.inl ⟨⟨hi0, hj0⟩, hin, h⟩
      · left
        refine ⟨⟨hi0, hj0⟩, hin, ?_⟩
        intro hle; apply h; nlinarith
      · exact Or.inr ⟨⟨hi0, hj0⟩, hin, h⟩
      · right
        refine ⟨⟨hi0, hj0⟩, hin, ?_⟩
        intro hle; apply h; nlinarith
    · rintro (⟨⟨hi0, hj0⟩, hin, hout⟩ | ⟨⟨hi0, hj0⟩, hin, hout⟩)
      · exact ⟨⟨hin, Or.inl hout⟩, hi0, hj0⟩
      · exact ⟨⟨hin, Or.inr (Or.inr (Or.inl hout))⟩, hi0, hj0⟩
  -- |E| = R + 1
  have hE_card : E.ncard = R + 1 := by
    let f : ℕ → ℤ × ℤ := fun j => ((Nat.sqrt (R ^ 2 - j ^ 2) : ℤ), (j : ℤ))
    have hfinj : Function.Injective f := fun j₁ j₂ h => by
      have := congrArg Prod.snd h
      simp only [f] at this
      exact_mod_cast this
    have hE_eq : E = f '' ((Finset.range (R + 1) : Finset ℕ) : Set ℕ) := by
      ext ⟨i, j⟩
      simp only [E, Q1, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe,
        Finset.mem_range, f, Prod.mk.injEq, mem_support_origin_iff]
      constructor
      · rintro ⟨⟨hi0, hj0⟩, hin, hout⟩
        have hj_le : j.toNat ≤ R := by
          have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
          have : (j.toNat : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 := by nlinarith
          have : j.toNat ^ 2 ≤ R ^ 2 := by exact_mod_cast this
          nlinarith
        have hj_sq : j.toNat ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left hj_le 2
        refine ⟨j.toNat, by omega, ?_, Int.toNat_of_nonneg hj0⟩
        have hi_eq : (i.toNat : ℤ) = i := Int.toNat_of_nonneg hi0
        have hj_eq : (j.toNat : ℤ) = j := Int.toNat_of_nonneg hj0
        have h1 : i.toNat ^ 2 ≤ R ^ 2 - j.toNat ^ 2 := by
          have h1' : i.toNat ^ 2 + j.toNat ^ 2 ≤ R ^ 2 := by
            exact_mod_cast (show (i.toNat : ℤ) ^ 2 + (j.toNat : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 by
              rw [hi_eq, hj_eq]; exact hin)
          omega
        have h2 : R ^ 2 - j.toNat ^ 2 < (i.toNat + 1) ^ 2 := by
          have h2' : R ^ 2 < (i.toNat + 1) ^ 2 + j.toNat ^ 2 := by
            have : (R : ℤ) ^ 2 < ((i.toNat + 1 : ℕ) : ℤ) ^ 2 + (j.toNat : ℤ) ^ 2 := by
              push_cast; rw [hi_eq, hj_eq]; linarith [not_le.1 hout]
            exact_mod_cast this
          omega
        have hsq : Nat.sqrt (R ^ 2 - j.toNat ^ 2) = i.toNat :=
          le_antisymm (Nat.lt_succ_iff.1 (Nat.sqrt_lt'.2 h2)) (Nat.le_sqrt'.2 h1)
        rw [hsq, hi_eq]
      · rintro ⟨jn, hjn, rfl, rfl⟩
        have hjn_le : jn ≤ R := by omega
        have hjn_sq : jn ^ 2 ≤ R ^ 2 := Nat.pow_le_pow_left hjn_le 2
        refine ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩, ?_, ?_⟩
        · have h1 : Nat.sqrt (R ^ 2 - jn ^ 2) ^ 2 ≤ R ^ 2 - jn ^ 2 := by
            rw [sq]; exact Nat.sqrt_le _
          have h2 : Nat.sqrt (R ^ 2 - jn ^ 2) ^ 2 + jn ^ 2 ≤ R ^ 2 := by omega
          exact_mod_cast h2
        · have h1 : R ^ 2 - jn ^ 2 < (Nat.sqrt (R ^ 2 - jn ^ 2) + 1) ^ 2 := by
            calc R ^ 2 - jn ^ 2
                < (Nat.sqrt (R ^ 2 - jn ^ 2) + 1) * (Nat.sqrt (R ^ 2 - jn ^ 2) + 1) :=
                  Nat.lt_succ_sqrt _
              _ = (Nat.sqrt (R ^ 2 - jn ^ 2) + 1) ^ 2 := (sq _).symm
          have h2 : R ^ 2 < (Nat.sqrt (R ^ 2 - jn ^ 2) + 1) ^ 2 + jn ^ 2 := by omega
          have h2' : (R : ℤ) ^ 2 < ((Nat.sqrt (R ^ 2 - jn ^ 2) : ℤ) + 1) ^ 2 + (jn : ℤ) ^ 2 := by
            exact_mod_cast h2
          omega
    rw [hE_eq, Set.ncard_image_of_injective _ hfinj, Set.ncard_coe_finset, Finset.card_range]
  -- |N| = R + 1 by swapping coordinates
  have hN_card : N.ncard = R + 1 := by
    have hswap : N = Prod.swap '' E := by
      ext ⟨i, j⟩
      simp only [N, E, Q1, Set.mem_image, Set.mem_ofPred_eq, mem_support_origin_iff, Prod.exists,
        Prod.swap_prod_mk, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hi0, hj0⟩, hin, hout⟩
        exact ⟨j, i, ⟨⟨hj0, hi0⟩, by linarith, by intro h; apply hout; linarith⟩, rfl, rfl⟩
      · rintro ⟨a, b, ⟨⟨ha0, hb0⟩, hin, hout⟩, rfl, rfl⟩
        exact ⟨⟨hb0, ha0⟩, by linarith, by intro h; apply hout; linarith⟩
    rw [hswap, Set.ncard_image_of_injective _ Prod.swap_injective, hE_card]
  -- |E ∩ N| = (corners R 0 0).ncard
  have hEN_card : (E ∩ N).ncard = (corners (R : ℝ) 0 0).ncard := by
    let ψ : ℤ × ℤ → ℝ × ℝ := fun p => ((p.1 : ℝ), (p.2 : ℝ))
    have hψ_inj : Function.Injective ψ := fun p q h => by
      simp only [ψ, Prod.mk.injEq, Int.cast_inj] at h
      exact Prod.ext h.1 h.2
    have hImg : ψ '' (E ∩ N) = corners (R : ℝ) 0 0 := by
      ext ⟨x, y⟩
      simp only [Set.mem_image, Set.mem_inter_iff, E, N, Q1, Set.mem_ofPred_eq,
        ψ, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨i, j⟩, ⟨⟨⟨hi0, hj0⟩, hin, houtx⟩, ⟨_, _, houty⟩⟩, rfl, rfl⟩
        rw [mem_support_origin_iff] at hin houtx houty
        dsimp only at hi0 hj0 houtx houty
        refine ⟨⟨⟨i, by simp [abs_of_nonneg (show (0 : ℝ) ≤ i by exact_mod_cast hi0)]⟩,
                 ⟨j, by simp [abs_of_nonneg (show (0 : ℝ) ≤ j by exact_mod_cast hj0)]⟩,
                 by dsimp only; exact_mod_cast hin⟩, ?_⟩
        rintro ⟨x', y'⟩ ⟨⟨i', rfl⟩, ⟨j', rfl⟩, hsq⟩ ⟨hx', hy'⟩
        dsimp only [Prod.le_def] at hx' hy' hsq ⊢
        simp only [sub_zero] at hx' hy' hsq ⊢
        rw [abs_intCast_eq_natAbs i'] at hx' hsq ⊢
        rw [abs_intCast_eq_natAbs j'] at hy' hsq ⊢
        have hi'_ge : i ≤ (i'.natAbs : ℤ) := by exact_mod_cast hx'
        have hj'_ge : j ≤ (j'.natAbs : ℤ) := by exact_mod_cast hy'
        have hsq_int : (i'.natAbs : ℤ) ^ 2 + (j'.natAbs : ℤ) ^ 2 ≤ (R : ℤ) ^ 2 := by exact_mod_cast hsq
        have hi'_le : (i'.natAbs : ℤ) ≤ i := by
          by_contra! hgt
          apply houtx
          nlinarith
        have hj'_le : (j'.natAbs : ℤ) ≤ j := by
          by_contra! hgt
          apply houty
          nlinarith
        exact ⟨by dsimp only; exact_mod_cast hi'_le, by dsimp only; exact_mod_cast hj'_le⟩
      · intro hc
        obtain ⟨⟨i0, rfl⟩, ⟨j0, rfl⟩, hsq⟩ := hc.prop
        dsimp only at hsq
        simp only [sub_zero] at hsq
        set i : ℤ := (i0.natAbs : ℤ)
        set j : ℤ := (j0.natAbs : ℤ)
        have hi_eq : (i : ℝ) = |(i0 : ℝ)| := (abs_intCast_eq_natAbs i0).symm
        have hj_eq : (j : ℝ) = |(j0 : ℝ)| := (abs_intCast_eq_natAbs j0).symm
        have hsq_int : i ^ 2 + j ^ 2 ≤ (R : ℤ) ^ 2 := by
          have : (i : ℝ) ^ 2 + (j : ℝ) ^ 2 ≤ (R : ℝ) ^ 2 := by rw [hi_eq, hj_eq]; exact hsq
          exact_mod_cast this
        have hi_nn : (0 : ℝ) ≤ (i : ℝ) := by simp [i]
        have hj_nn : (0 : ℝ) ≤ (j : ℝ) := by simp [j]
        refine ⟨(i, j), ⟨⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩,
                          mem_support_origin_iff.2 hsq_int, ?_⟩,
                         ⟨⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩,
                          mem_support_origin_iff.2 hsq_int, ?_⟩⟩,
                by simpa using hi_eq, by simpa using hj_eq⟩
        · intro hle
          rw [mem_support_origin_iff] at hle
          dsimp only at hle
          have hmem : (((i + 1 : ℤ) : ℝ), (j : ℝ)) ∈ quarterDisk (R : ℝ) 0 0 := by
            refine ⟨⟨i + 1, by simp; linarith⟩,
                    ⟨j, by simp [abs_of_nonneg hj_nn]⟩,
                    by dsimp only; exact_mod_cast hle⟩
          have hle_p : (|(i0 : ℝ) - 0|, |(j0 : ℝ) - 0|) ≤ (((i + 1 : ℤ) : ℝ), (j : ℝ)) := by
            simp only [Prod.le_def, sub_zero, ← hi_eq, ← hj_eq]
            exact ⟨by push_cast; linarith, le_rfl⟩
          have heq := hc.eq_of_le hmem hle_p
          have h1 := congrArg Prod.fst heq
          simp only [sub_zero, ← hi_eq] at h1
          push_cast at h1; linarith
        · intro hle
          rw [mem_support_origin_iff] at hle
          dsimp only at hle
          have hmem : ((i : ℝ), ((j + 1 : ℤ) : ℝ)) ∈ quarterDisk (R : ℝ) 0 0 := by
            refine ⟨⟨i, by simp [abs_of_nonneg hi_nn]⟩,
                    ⟨j + 1, by simp; linarith⟩,
                    by dsimp only; exact_mod_cast hle⟩
          have hle_p : (|(i0 : ℝ) - 0|, |(j0 : ℝ) - 0|) ≤ ((i : ℝ), ((j + 1 : ℤ) : ℝ)) := by
            simp only [Prod.le_def, sub_zero, ← hi_eq, ← hj_eq]
            exact ⟨le_rfl, by push_cast; linarith⟩
          have heq := hc.eq_of_le hmem hle_p
          have h2 := congrArg Prod.snd heq
          simp only [sub_zero, ← hj_eq] at h2
          push_cast at h2; linarith
    rw [← hImg, Set.ncard_image_of_injective _ hψ_inj]
  have hfinE : E.Finite := hfin_supp.subset fun _ h => h.2.1
  have hfinN : N.Finite := hfin_supp.subset fun _ h => h.2.1
  have hBQ1_card : (boundaryPixels R ∩ Q1).ncard + (corners (R : ℝ) 0 0).ncard = 2 * R + 2 := by
    rw [hBQ1, ← hEN_card, Set.ncard_union_add_ncard_inter E N hfinE hfinN, hE_card, hN_card]
    omega
  set S0 : Set (ℤ × ℤ) := {p ∈ boundaryPixels R | 0 < p.1 ∧ 0 ≤ p.2}
  have hfin0 : S0.Finite := hfin_B.subset fun _ h => h.1
  have hB_eq_4S0 : (boundaryPixels R).ncard = 4 * S0.ncard :=
    ncard_boundaryPixels_eq_four_mul hR hfin_B
  -- `boundaryPixels R ∩ Q1 = insert (0, R) S0` with `(0, R) ∉ S0`
  have hQ1_eq_ins : boundaryPixels R ∩ Q1 = insert ((0 : ℤ), (R : ℤ)) S0 := by
    ext ⟨i, j⟩
    simp only [Set.mem_inter_iff, Q1, Set.mem_insert_iff, S0, Set.mem_ofPred_eq, Prod.mk.injEq]
    constructor
    · rintro ⟨hB, hi0, hj0⟩
      by_cases hi : 0 < i
      · exact Or.inr ⟨hB, hi, hj0⟩
      · left
        have hi_eq : i = 0 := by omega
        subst hi_eq
        refine ⟨rfl, ?_⟩
        simp only [boundaryPixels, Set.mem_ofPred_eq, mem_support_origin_iff] at hB
        rcases hB with ⟨hin, hnb⟩
        have hj_le : j ≤ (R : ℤ) := by nlinarith
        by_contra! hne
        have hj_lt : j ≤ (R : ℤ) - 1 := by omega
        rcases hnb with h | h | h | h <;> apply h <;> nlinarith
    · rintro (⟨rfl, rfl⟩ | ⟨hB, hi, hj⟩)
      · refine ⟨?_, le_rfl, Nat.cast_nonneg R⟩
        simp only [boundaryPixels, Set.mem_ofPred_eq, mem_support_origin_iff]
        refine ⟨by norm_num, Or.inr (Or.inr (Or.inl ?_))⟩
        nlinarith
      · exact ⟨hB, by omega, hj⟩
  have h0R_not : ((0 : ℤ), (R : ℤ)) ∉ S0 := by simp [S0]
  have hS0_card : S0.ncard + 1 = (boundaryPixels R ∩ Q1).ncard := by
    rw [hQ1_eq_ins, Set.ncard_insert_of_notMem h0R_not hfin0]
  have hrank : (corners (R : ℝ) 0 0).ncard = 2 * R + 1 - ⌊Real.sqrt 2 * (R : ℝ)⌋₊ := by
    have h := eRank_disk_origin ℚ hR
    rw [eRank_disk] at h
    exact_mod_cast h
  have hlt := floor_sqrt_two_mul_lt_two_mul hR
  constructor <;> omega

/-- `rem:boundary-equiv`, boundary-pixel count stated with `rank_F D_R(0, 0)` over any field `F`. -/
theorem ncard_boundaryPixels_eRank (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) :
    (boundaryPixels R).ncard = 4 * (2 * R + 1 - (disk F (R : ℝ) 0 0).eRank.toNat) ∧
    (boundaryPixels R).ncard = 4 * ⌊Real.sqrt 2 * (R : ℝ)⌋₊ := by
  rw [eRank_disk, ENat.toNat_natCast]
  exact ncard_boundaryPixels hR

/-- The `(2R + 1) × (2R + 1)` centred box submatrix of `D_R(0, 0)`. -/
noncomputable def boxDiskOrigin (F : Type*) [Zero F] [One F] (R : ℕ) :
    Matrix (Fin (2 * R + 1)) (Fin (2 * R + 1)) F :=
  (disk F (R : ℝ) 0 0).submatrix (fun k : Fin (2 * R + 1) => (k : ℤ) - R)
    (fun k : Fin (2 * R + 1) => (k : ℤ) - R)

/-- `rem:boundary-equiv`, nullity on `[-R, R]²`:
the centred `(2R + 1) × (2R + 1)` matrix has nullity `⌊√2 R⌋` over every field `F`. -/
theorem finrank_ker_boxDiskOrigin (F : Type*) [Field F] {R : ℕ} (hR : 1 ≤ R) :
    Module.finrank F (LinearMap.ker (boxDiskOrigin F R).mulVecLin) =
      ⌊Real.sqrt 2 * (R : ℝ)⌋₊ := by
  classical
  let ι : Fin (2 * R + 1) → ℤ := fun k => (k : ℤ) - R
  have hι_inj : Function.Injective ι := fun a b h => by
    simp only [ι] at h
    exact Fin.ext (by omega)
  have hsupp_in_range : ∀ i j : ℤ, (i, j) ∈ support (R : ℝ) 0 0 →
      i ∈ Set.range ι ∧ j ∈ Set.range ι := by
    intro i j h
    rw [mem_support_origin_iff] at h
    have hi1 : -(R : ℤ) ≤ i := by nlinarith
    have hi2 : i ≤ (R : ℤ) := by nlinarith
    have hj1 : -(R : ℤ) ≤ j := by nlinarith
    have hj2 : j ≤ (R : ℤ) := by nlinarith
    exact ⟨⟨⟨(i + R).toNat, by omega⟩, by simp only [ι]; omega⟩,
           ⟨⟨(j + R).toNat, by omega⟩, by simp only [ι]; omega⟩⟩
  -- Prove `(boxDiskOrigin F R).rank = (corners R 0 0).ncard`
  have hrank_eq : (boxDiskOrigin F R).rank = (corners (R : ℝ) 0 0).ncard := by
    have he1 : (boxDiskOrigin F R).eRank = (disk F (R : ℝ) 0 0).eRank := by
      -- Upper bound via submatrix, lower bound via unit lower triangular minor
      apply le_antisymm
      · exact Matrix.eRank_submatrix_le _ _ _
      · rw [eRank_disk]
        obtain ⟨e, f, -, -, hdiag, hupper⟩ := exists_unitriangular_minor F (R : ℝ) 0 0
        have he_mem : ∀ p, e p ∈ Set.range ι := fun p => by
          have hp : disk F (R : ℝ) 0 0 (e p) (f p) ≠ 0 := by
            have := hdiag p; simp only [Matrix.submatrix_apply] at this; rw [this]; exact one_ne_zero
          exact (hsupp_in_range _ _ ((disk_apply_ne_zero F).1 hp)).1
        have hf_mem : ∀ p, f p ∈ Set.range ι := fun p => by
          have hp : disk F (R : ℝ) 0 0 (e p) (f p) ≠ 0 := by
            have := hdiag p; simp only [Matrix.submatrix_apply] at this; rw [this]; exact one_ne_zero
          exact (hsupp_in_range _ _ ((disk_apply_ne_zero F).1 hp)).2
        choose e' he' using he_mem
        choose f' hf' using hf_mem
        let T : Matrix (Fin (corners (R : ℝ) 0 0).ncard) (Fin (corners (R : ℝ) 0 0).ncard) F :=
          (boxDiskOrigin F R).submatrix e' f'
        have hT_eq : T = (disk F (R : ℝ) 0 0).submatrix e f := by
          ext p q
          simp only [T, boxDiskOrigin, Matrix.submatrix_apply]
          rw [show ((e' p : ℤ) - (R : ℤ)) = ι (e' p) from rfl, he',
              show ((f' q : ℤ) - (R : ℤ)) = ι (f' q) from rfl, hf']
        have hT_det : T.det = 1 := by
          rw [hT_eq, Matrix.det_of_isLowerTriangular]
          · exact Finset.prod_eq_one fun p _ => hdiag p
          · intro p q hpq; exact hupper p q hpq
        have hT_eRank : ((corners (R : ℝ) 0 0).ncard : ℕ∞) ≤ T.eRank := by
          have hli : LinearIndependent F T.col :=
            Matrix.linearIndependent_cols_of_det_ne_zero (by rw [hT_det]; exact one_ne_zero)
          have h3 : LinearIndependent F (fun q : Fin (corners (R : ℝ) 0 0).ncard =>
              (⟨T.col q, Submodule.subset_span ⟨q, rfl⟩⟩ : Submodule.span F (Set.range T.col))) :=
            LinearIndependent.of_comp (Submodule.subtype _) hli
          have hc : ((corners (R : ℝ) 0 0).ncard : Cardinal) ≤ T.cRank := by
            simpa [Matrix.cRank] using h3.cardinal_lift_le_rank
          have hle := OrderHomClass.mono Cardinal.toENat hc
          simpa [Matrix.eRank] using hle
        exact hT_eRank.trans (Matrix.eRank_submatrix_le _ e' f')
    rw [← Matrix.eRank_toNat_eq_rank, he1, eRank_disk, ENat.toNat_natCast]
  have hrank_val : (boxDiskOrigin F R).rank = 2 * R + 1 - ⌊Real.sqrt 2 * (R : ℝ)⌋₊ := by
    rw [hrank_eq]
    have h := eRank_disk_origin F hR
    rw [eRank_disk] at h
    exact_mod_cast h
  have hrn := LinearMap.finrank_range_add_finrank_ker (boxDiskOrigin F R).mulVecLin
  rw [Module.finrank_fin_fun] at hrn
  have hrange : Module.finrank F (LinearMap.range (boxDiskOrigin F R).mulVecLin) =
      (boxDiskOrigin F R).rank := rfl
  rw [hrange, hrank_val] at hrn
  have hlt := floor_sqrt_two_mul_lt_two_mul hR
  omega

/-- `rem:boundary-equiv`, asymptotic zero-eigenvalue fraction:
`⌊√2 R⌋ / (2R + 1) → 1 / √2` as `R → ∞`. -/
theorem tendsto_nullity_fraction :
    Filter.Tendsto (fun R : ℕ => (⌊Real.sqrt 2 * (R : ℝ)⌋₊ : ℝ) / (2 * (R : ℝ) + 1))
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
  have hlim_hi : Filter.Tendsto (fun R : ℕ => (Real.sqrt 2 * (R : ℝ)) / (2 * (R : ℝ) + 1))
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
    have h1 : ∀ᶠ R : ℕ in Filter.atTop,
        (Real.sqrt 2 * (R : ℝ)) / (2 * (R : ℝ) + 1) =
          Real.sqrt 2 / (2 + 1 / (R : ℝ)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with R hR
      have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
      field_simp [hRpos.ne']
    rw [Filter.tendsto_congr' h1]
    have hinv : Filter.Tendsto (fun R : ℕ => (1 : ℝ) / (R : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hden : Filter.Tendsto (fun R : ℕ => (2 : ℝ) + 1 / (R : ℝ)) Filter.atTop (nhds 2) := by
      simpa using tendsto_const_nhds.add hinv
    have hq := (tendsto_const_nhds (x := Real.sqrt 2)).div hden (by norm_num : (2 : ℝ) ≠ 0)
    have heq_lim : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      have h2ne : Real.sqrt 2 ≠ 0 := by positivity
      field_simp [h2ne]; linarith
    rw [← heq_lim]
    exact hq
  have hlim_lo : Filter.Tendsto (fun R : ℕ => (Real.sqrt 2 * (R : ℝ) - 1) / (2 * (R : ℝ) + 1))
      Filter.atTop (nhds (1 / Real.sqrt 2)) := by
    have hsplit : (fun R : ℕ => (Real.sqrt 2 * (R : ℝ) - 1) / (2 * (R : ℝ) + 1)) =
        fun R : ℕ => (Real.sqrt 2 * (R : ℝ)) / (2 * (R : ℝ) + 1) - 1 / (2 * (R : ℝ) + 1) := by
      ext R; ring
    rw [hsplit]
    have hsub0 : Filter.Tendsto (fun R : ℕ => (1 : ℝ) / (2 * (R : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        ((Filter.Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2)
          tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds)
    simpa using hlim_hi.sub hsub0
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlim_lo hlim_hi ?_ ?_
  · intro R
    have hden : (0 : ℝ) < 2 * (R : ℝ) + 1 := by positivity
    have hlt : Real.sqrt 2 * (R : ℝ) - 1 ≤ (⌊Real.sqrt 2 * (R : ℝ)⌋₊ : ℝ) := by
      linarith [Nat.lt_floor_add_one (Real.sqrt 2 * (R : ℝ))]
    exact div_le_div_of_nonneg_right hlt hden.le
  · intro R
    have hden : (0 : ℝ) < 2 * (R : ℝ) + 1 := by positivity
    have hle : (⌊Real.sqrt 2 * (R : ℝ)⌋₊ : ℝ) ≤ Real.sqrt 2 * (R : ℝ) :=
      Nat.floor_le (by positivity)
    exact div_le_div_of_nonneg_right hle hden.le

end BoundaryEquiv

section ChangedEntries1000

private def isqrtLoop : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, n, lo, hi =>
    let mid := (lo + hi) / 2
    if mid * mid ≤ n then isqrtLoop fuel n mid hi else isqrtLoop fuel n lo mid

private lemma isqrtLoop_spec : ∀ fuel n lo hi,
    lo ≤ hi → lo * lo ≤ n → n < hi * hi → hi - lo ≤ 2 ^ fuel →
    (isqrtLoop fuel n lo hi) * (isqrtLoop fuel n lo hi) ≤ n ∧
    n < (isqrtLoop fuel n lo hi + 1) * (isqrtLoop fuel n lo hi + 1)
  | 0, n, lo, hi, _, hlo, hhi, hdiff => by
    have hhi_le : hi ≤ lo + 1 := by simp at hdiff; omega
    refine ⟨hlo, lt_of_lt_of_le hhi (Nat.mul_le_mul hhi_le hhi_le)⟩
  | fuel + 1, n, lo, hi, hle, hlo, hhi, hdiff => by
    have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
    dsimp only [isqrtLoop]
    split_ifs with hmid
    · exact isqrtLoop_spec fuel n ((lo + hi) / 2) hi (by omega) hmid hhi (by omega)
    · exact isqrtLoop_spec fuel n lo ((lo + hi) / 2) (by omega) hlo (by omega) (by omega)

private def fastSqrt (n : ℕ) : ℕ :=
  isqrtLoop 12 n 0 4096

private lemma fastSqrt_eq_sqrt {n : ℕ} (hn : n ≤ 16000000) : fastSqrt n = Nat.sqrt n := by
  have ⟨h1, h2⟩ := isqrtLoop_spec 12 n 0 4096 (by norm_num) (by norm_num) (by omega) (by norm_num)
  exact le_antisymm (Nat.le_sqrt.2 h1) (Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 h2))

private def rowDiff1000 (k : ℕ) : ℕ :=
  let i : ℤ := (k : ℤ) - 1000
  let h0 : ℤ := (Nat.sqrt (1000000 - i.natAbs ^ 2) : ℤ)
  let L0 : ℤ := -h0
  let U0 : ℤ := h0
  let a : ℕ := (4 * i - 1).natAbs ^ 2
  if a ≤ 16000000 then
    let t : ℕ := Nat.sqrt (16000000 - a)
    let L1 : ℤ := -(((t - 1) / 4 : ℕ) : ℤ)
    let U1 : ℤ := (((t + 1) / 4 : ℕ) : ℤ)
    let c0 : ℕ := (U0 - L0 + 1).toNat
    let c1 : ℕ := (U1 - L1 + 1).toNat
    let inter : ℕ := (min U0 U1 - max L0 L1 + 1).toNat
    c0 + c1 - 2 * inter
  else
    (U0 - L0 + 1).toNat

private def fastRowDiff1000 (k : ℕ) : ℕ :=
  if k < 2001 then
    let iAbs : ℕ := if k ≥ 1000 then k - 1000 else 1000 - k
    let h0 : ℕ := fastSqrt (1000000 - iAbs * iAbs)
    let aBase : ℕ := if k > 1000 then 4 * (k - 1000) - 1 else 4 * (1000 - k) + 1
    let a : ℕ := aBase * aBase
    if a ≤ 16000000 then
      let t : ℕ := fastSqrt (16000000 - a)
      let l1 : ℕ := (t - 1) / 4
      let u1 : ℕ := (t + 1) / 4
      (2 * h0 + 1) + (u1 + l1 + 1) - 2 * (min h0 u1 + min h0 l1 + 1)
    else
      2 * h0 + 1
  else 0

private lemma fastRowDiff1000_eq {k : ℕ} (hk : k < 2001) :
    fastRowDiff1000 k = rowDiff1000 k := by
  simp only [fastRowDiff1000, hk, ↓reduceIte, rowDiff1000]
  have hiAbs : (if k ≥ 1000 then k - 1000 else 1000 - k) = ((k : ℤ) - 1000).natAbs := by
    split_ifs <;> omega
  have haBase : (if k > 1000 then 4 * (k - 1000) - 1 else 4 * (1000 - k) + 1) =
      (4 * ((k : ℤ) - 1000) - 1).natAbs := by
    split_ifs <;> omega
  rw [hiAbs, haBase, ← sq, ← sq]
  rw [fastSqrt_eq_sqrt (by omega)]
  set h0 : ℕ := Nat.sqrt (1000000 - ((k : ℤ) - 1000).natAbs ^ 2)
  set a : ℕ := (4 * ((k : ℤ) - 1000) - 1).natAbs ^ 2
  split_ifs with ha
  · rw [fastSqrt_eq_sqrt (by omega)]
    set t : ℕ := Nat.sqrt (16000000 - a)
    set l1 : ℕ := (t - 1) / 4
    set u1 : ℕ := (t + 1) / 4
    have hmin : min (h0 : ℤ) (u1 : ℤ) = ((min h0 u1 : ℕ) : ℤ) := by omega
    have hmax : max (-(h0 : ℤ)) (-(l1 : ℤ)) = -((min h0 l1 : ℕ) : ℤ) := by omega
    rw [hmin, hmax]
    omega
  · omega

private def treeSum (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, start => f start
  | d + 1, start => treeSum f d start + treeSum f d (start + 2 ^ d)

private lemma treeSum_eq (f : ℕ → ℕ) : ∀ d start,
    treeSum f d start = ∑ k ∈ Finset.Ico start (start + 2 ^ d), f k
  | 0, start => by simp [treeSum]
  | d + 1, start => by
    rw [treeSum, treeSum_eq f d start, treeSum_eq f d (start + 2 ^ d)]
    have hpow : start + 2 ^ (d + 1) = start + 2 ^ d + 2 ^ d := by ring
    rw [hpow, Finset.sum_Ico_consecutive _ (Nat.le_add_right _ _) (Nat.le_add_right _ _)]

private lemma treeSum_fastRowDiff1000 :
    treeSum fastRowDiff1000 11 0 = 1429 := by
  rfl

private lemma sumRowDiff1000_2001 :
    ∑ k ∈ Finset.range 2001, rowDiff1000 k = 1429 := by
  have h1 : ∑ k ∈ Finset.range 2001, rowDiff1000 k =
      ∑ k ∈ Finset.range 2001, fastRowDiff1000 k :=
    Finset.sum_congr rfl fun k hk => (fastRowDiff1000_eq (Finset.mem_range.1 hk)).symm
  have h2 : ∑ k ∈ Finset.range 2001, fastRowDiff1000 k =
      ∑ k ∈ Finset.Ico 0 (0 + 2 ^ 11), fastRowDiff1000 k := by
    rw [Nat.zero_add, ← Finset.range_eq_Ico]
    refine Finset.sum_subset (Finset.range_mono (by norm_num)) fun k _ hk => ?_
    simp only [Finset.mem_range, not_lt] at hk
    simp [fastRowDiff1000, not_lt.2 hk]
  rw [h1, h2, ← treeSum_eq, treeSum_fastRowDiff1000]

private lemma card_symmDiff_Icc (L0 U0 L1 U1 : ℤ) :
    (symmDiff (Finset.Icc L0 U0) (Finset.Icc L1 U1)).card =
      (U0 - L0 + 1).toNat + (U1 - L1 + 1).toNat - 2 * (min U0 U1 - max L0 L1 + 1).toNat := by
  have h1 : (Finset.Icc L0 U0 ∩ Finset.Icc L1 U1) = Finset.Icc (max L0 L1) (min U0 U1) := by
    ext x; simp [Finset.mem_Icc]; tauto
  have hu := Finset.card_union_add_card_inter (Finset.Icc L0 U0) (Finset.Icc L1 U1)
  have hsd : symmDiff (Finset.Icc L0 U0) (Finset.Icc L1 U1) =
      (Finset.Icc L0 U0 ∪ Finset.Icc L1 U1) \ (Finset.Icc L0 U0 ∩ Finset.Icc L1 U1) := by
    ext x
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
    tauto
  have hsub : (Finset.Icc L0 U0 ∩ Finset.Icc L1 U1) ⊆ (Finset.Icc L0 U0 ∪ Finset.Icc L1 U1) :=
    Finset.inter_subset_union
  rw [hsd, Finset.card_sdiff, Finset.inter_eq_left.2 hsub]
  have hle : (Finset.Icc L0 U0 ∩ Finset.Icc L1 U1).card ≤ (Finset.Icc L0 U0).card :=
    Finset.card_le_card Finset.inter_subset_left
  have hle2 : (Finset.Icc L0 U0 ∩ Finset.Icc L1 U1).card ≤ (Finset.Icc L1 U1).card :=
    Finset.card_le_card Finset.inter_subset_right
  have hc0 : (Finset.Icc L0 U0).card = (U0 - L0 + 1).toNat := by
    rw [Int.card_Icc]; congr 1; omega
  have hc1 : (Finset.Icc L1 U1).card = (U1 - L1 + 1).toNat := by
    rw [Int.card_Icc]; congr 1; omega
  have hci : (Finset.Icc L0 U0 ∩ Finset.Icc L1 U1).card = (min U0 U1 - max L0 L1 + 1).toNat := by
    rw [h1, Int.card_Icc]; congr 1; omega
  omega

open Classical in
/-- At `R = 1000`, `D_1000(0, 0)` and `D_1000(1/4, 1/4)` differ in exactly `1,429` of the
`4,004,001` entries of `[-1000, 1000]²` (over any field `F`). -/
theorem changed_entries_1000 (F : Type*) [Field F] :
    let box : Finset (ℤ × ℤ) := Finset.Icc (-1000 : ℤ) 1000 ×ˢ Finset.Icc (-1000 : ℤ) 1000
    box.card = 4004001 ∧
      (box.filter fun p : ℤ × ℤ =>
        disk F 1000 0 0 p.1 p.2 ≠ disk F 1000 (1 / 4) (1 / 4) p.1 p.2).card = 1429 := by
  intro box
  refine ⟨by simp only [box, Finset.card_product, Int.card_Icc]; decide, ?_⟩
  have hbox_eq : box.filter (fun p => disk F 1000 0 0 p.1 p.2 ≠ disk F 1000 (1 / 4) (1 / 4) p.1 p.2) =
      (Finset.Icc (-1000 : ℤ) 1000).biUnion fun i =>
        ((Finset.Icc (-1000 : ℤ) 1000).filter fun j =>
          disk F 1000 0 0 i j ≠ disk F 1000 (1 / 4) (1 / 4) i j).map
          ⟨fun j => (i, j), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨i, j⟩
    simp only [box, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨⟨hi, hj⟩, hne⟩
      exact ⟨i, hi, j, ⟨hj, hne⟩, rfl⟩
    · rintro ⟨i', hi', j', ⟨hj', hne⟩, heq⟩
      rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      exact ⟨⟨hi', hj'⟩, hne⟩
  rw [hbox_eq, Finset.card_biUnion]
  · simp only [Finset.card_map]
    -- Reindex `i ∈ Icc (-1000) 1000` by `k ∈ range 2001` via `i = k - 1000`
    have hreindex : (Finset.Icc (-1000 : ℤ) 1000) =
        (Finset.range 2001).image (fun k : ℕ => (k : ℤ) - 1000) := by
      ext i
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩
        exact ⟨(i + 1000).toNat, by omega, by omega⟩
      · rintro ⟨k, hk, rfl⟩
        omega
    rw [Finset.sum_congr hreindex (fun _ _ => rfl), Finset.sum_image (fun a _ b _ h => by omega)]
    rw [← sumRowDiff1000_2001]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk_lt : k < 2001 := Finset.mem_range.1 hk
    set i : ℤ := (k : ℤ) - 1000
    have hi_abs : i.natAbs ≤ 1000 := by omega
    have hi_sq : i.natAbs ^ 2 ≤ 1000000 :=
      le_trans (Nat.pow_le_pow_left hi_abs 2) (by norm_num)
    set h0 : ℤ := (Nat.sqrt (1000000 - i.natAbs ^ 2) : ℤ)
    have h0_le : h0 ≤ 1000 := by
      have : Nat.sqrt (1000000 - i.natAbs ^ 2) ≤ 1000 :=
        Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 (by omega))
      simp only [h0]; exact_mod_cast this
    -- Exact row interval for `(0, 0)`
    have hrow0 : ∀ j : ℤ, (i, j) ∈ support (1000 : ℝ) 0 0 ↔ j ∈ Finset.Icc (-h0) h0 := by
      intro j
      rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, mem_support_origin_iff, Finset.mem_Icc]
      have hi2 : i ^ 2 = (i.natAbs : ℤ) ^ 2 := (Int.natAbs_sq i).symm
      have hj2 : j ^ 2 = (j.natAbs : ℤ) ^ 2 := (Int.natAbs_sq j).symm
      constructor
      · intro h
        have hnat : j.natAbs ^ 2 ≤ 1000000 - i.natAbs ^ 2 := by
          have : (i.natAbs : ℤ) ^ 2 + (j.natAbs : ℤ) ^ 2 ≤ 1000000 := by
            rw [← hi2, ← hj2]; norm_num at h; exact h
          have : i.natAbs ^ 2 + j.natAbs ^ 2 ≤ 1000000 := by exact_mod_cast this
          omega
        have hle := Nat.le_sqrt'.2 hnat
        have hle' : (j.natAbs : ℤ) ≤ h0 := by simp only [h0]; exact_mod_cast hle
        omega
      · intro ⟨hj1, hj2'⟩
        have hle : j.natAbs ≤ Nat.sqrt (1000000 - i.natAbs ^ 2) := by omega
        have hsq : j.natAbs ^ 2 ≤ 1000000 - i.natAbs ^ 2 :=
          le_trans (Nat.pow_le_pow_left hle 2) (Nat.sqrt_le' _)
        have hleZ : (i.natAbs : ℤ) ^ 2 + (j.natAbs : ℤ) ^ 2 ≤ 1000000 := by
          exact_mod_cast (show i.natAbs ^ 2 + j.natAbs ^ 2 ≤ 1000000 by omega)
        norm_num; rw [hi2, hj2]; exact hleZ
    -- Exact row interval for `(1/4, 1/4)`
    have hsupp1_iff : ∀ j : ℤ,
        (i, j) ∈ support (1000 : ℝ) (1 / 4) (1 / 4) ↔
          (4 * i - 1).natAbs ^ 2 + (4 * j - 1).natAbs ^ 2 ≤ 16000000 := by
      intro j
      simp only [support, Set.mem_ofPred_eq]
      have hid : ((i : ℝ) - 1 / 4) ^ 2 + ((j : ℝ) - 1 / 4) ^ 2 ≤ (1000 : ℝ) ^ 2 ↔
          (4 * (i : ℝ) - 1) ^ 2 + (4 * (j : ℝ) - 1) ^ 2 ≤ 16000000 := by
        constructor <;> intro h <;> linarith
      rw [hid]
      have hcast : (4 * (i : ℝ) - 1) ^ 2 + (4 * (j : ℝ) - 1) ^ 2 =
          (((4 * i - 1).natAbs ^ 2 + (4 * j - 1).natAbs ^ 2 : ℕ) : ℝ) := by
        have h1 : (4 * (i : ℝ) - 1) ^ 2 = ((4 * i - 1).natAbs : ℝ) ^ 2 := by
          symm
          rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]
          push_cast; rfl
        have h2 : (4 * (j : ℝ) - 1) ^ 2 = ((4 * j - 1).natAbs : ℝ) ^ 2 := by
          symm
          rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq]
          push_cast; rfl
        push_cast; rw [h1, h2]
      rw [hcast]
      exact_mod_cast Iff.rfl
    -- Rewrite the filter as a symmetric difference of intervals
    have hne_iff : ∀ j : ℤ,
        disk F 1000 0 0 i j ≠ disk F 1000 (1 / 4) (1 / 4) i j ↔
          ((i, j) ∈ support (1000 : ℝ) 0 0 ↔ (i, j) ∉ support (1000 : ℝ) (1 / 4) (1 / 4)) := by
      intro j
      simp only [disk]
      split_ifs with h1 h2 h2
      · simp only [ne_eq, not_true_eq_false, false_iff]
        exact fun h => h.1 h1 h2
      · simp only [ne_eq, one_ne_zero, not_false_eq_true, true_iff]
        exact ⟨fun _ => h2, fun _ => h1⟩
      · simp only [ne_eq, zero_ne_one, not_false_eq_true, true_iff]
        exact ⟨fun h => absurd h h1, fun h => absurd h2 h⟩
      · simp only [ne_eq, not_true_eq_false, false_iff]
        exact fun h => h1 (h.2 h2)
    simp only [rowDiff1000]
    set a : ℕ := (4 * i - 1).natAbs ^ 2
    by_cases ha : a ≤ 16000000
    · rw [if_pos ha]
      set t : ℕ := Nat.sqrt (16000000 - a)
      have ha_odd : a % 2 = 1 := by
        have hmod : (4 * i - 1).natAbs % 2 = 1 := by omega
        have : a % 2 = ((4 * i - 1).natAbs % 2) ^ 2 % 2 := by rw [Nat.pow_mod]
        rw [this, hmod]; norm_num
      have ht_ge1 : 1 ≤ t := by
        have : 1 ≤ 16000000 - a := by omega
        exact Nat.le_sqrt'.2 (by omega)
      set L1 : ℤ := -(((t - 1) / 4 : ℕ) : ℤ)
      set U1 : ℤ := (((t + 1) / 4 : ℕ) : ℤ)
      have hrow1 : ∀ j : ℤ, (i, j) ∈ support (1000 : ℝ) (1 / 4) (1 / 4) ↔
          j ∈ Finset.Icc L1 U1 := by
        intro j
        rw [hsupp1_iff, Finset.mem_Icc]
        have h1 : a + (4 * j - 1).natAbs ^ 2 ≤ 16000000 ↔ (4 * j - 1).natAbs ≤ t := by
          constructor
          · intro h; exact Nat.le_sqrt'.2 (by omega)
          · intro h
            have := le_trans (Nat.pow_le_pow_left h 2) (Nat.sqrt_le' (16000000 - a))
            omega
        rw [h1]
        have h2 : (4 * j - 1).natAbs ≤ t ↔ -(t : ℤ) ≤ 4 * j - 1 ∧ 4 * j - 1 ≤ (t : ℤ) := by
          omega
        rw [h2]
        simp only [L1, U1]
        omega
      have hU1_le : U1 ≤ 1000 := by
        have : t ≤ 4000 := Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 (by omega))
        simp only [U1]; omega
      have hL1_ge : -1000 ≤ L1 := by
        have : t ≤ 4000 := Nat.lt_succ_iff.1 (Nat.sqrt_lt.2 (by omega))
        simp only [L1]; omega
      have hset : (Finset.Icc (-1000 : ℤ) 1000).filter
            (fun j => disk F 1000 0 0 i j ≠ disk F 1000 (1 / 4) (1 / 4) i j) =
          symmDiff (Finset.Icc (-h0) h0) (Finset.Icc L1 U1) := by
        ext j
        simp only [Finset.mem_filter, hne_iff, hrow0, hrow1, Finset.mem_symmDiff]
        constructor
        · rintro ⟨_, h⟩
          by_cases h0' : j ∈ Finset.Icc (-h0) h0
          · exact Or.inl ⟨h0', h.1 h0'⟩
          · exact Or.inr ⟨by_contra fun h1' => h0' (h.2 h1'), h0'⟩
        · intro h
          refine ⟨?_, ?_⟩
          · rw [Finset.mem_Icc]
            rcases h with ⟨h0', _⟩ | ⟨h1', _⟩
            · rw [Finset.mem_Icc] at h0'; omega
            · rw [Finset.mem_Icc] at h1'; omega
          · rcases h with ⟨h0', h1'⟩ | ⟨h1', h0'⟩
            · exact ⟨fun _ => h1', fun _ => h0'⟩
            · exact ⟨fun h' => absurd h' h0', fun h' => absurd h1' h'⟩
      rw [hset, card_symmDiff_Icc]
    · rw [if_neg ha]
      have hrow1_empty : ∀ j : ℤ, (i, j) ∉ support (1000 : ℝ) (1 / 4) (1 / 4) := by
        intro j h
        rw [hsupp1_iff] at h
        omega
      have hset : (Finset.Icc (-1000 : ℤ) 1000).filter
            (fun j => disk F 1000 0 0 i j ≠ disk F 1000 (1 / 4) (1 / 4) i j) =
          Finset.Icc (-h0) h0 := by
        ext j
        simp only [Finset.mem_filter, hne_iff, hrow0, hrow1_empty]
        constructor
        · rintro ⟨_, h⟩; exact h.2 id
        · intro hj0
          have hj0' := Finset.mem_Icc.1 hj0
          exact ⟨Finset.mem_Icc.2 ⟨by omega, by omega⟩, ⟨fun _ => id, fun _ => hj0⟩⟩
      rw [hset, Int.card_Icc]; congr 1; simp only [h0, i]; omega
  · intro i₁ _ i₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    obtain ⟨j₁, -, rfl⟩ := Finset.mem_map.1 hp1
    obtain ⟨j₂, -, h⟩ := Finset.mem_map.1 hp2
    exact hne (Prod.mk.inj h).1.symm

open Classical in
/-- On the whole lattice `ℤ × ℤ`, `D_1000(0, 0)` and `D_1000(1/4, 1/4)` also differ in
exactly `1,429` entries (both matrices vanish outside `[-1000, 1000]²`). -/
theorem changed_entries_1000_all (F : Type*) [Field F] :
    {p : ℤ × ℤ | disk F 1000 0 0 p.1 p.2 ≠ disk F 1000 (1 / 4) (1 / 4) p.1 p.2}.ncard = 1429 := by
  let box : Finset (ℤ × ℤ) := Finset.Icc (-1000 : ℤ) 1000 ×ˢ Finset.Icc (-1000 : ℤ) 1000
  have heq : {p : ℤ × ℤ | disk F 1000 0 0 p.1 p.2 ≠ disk F 1000 (1 / 4) (1 / 4) p.1 p.2} =
      ((box.filter fun p => disk F 1000 0 0 p.1 p.2 ≠ disk F 1000 (1 / 4) (1 / 4) p.1 p.2 :
        Finset (ℤ × ℤ)) : Set (ℤ × ℤ)) := by
    ext ⟨i, j⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, box, Finset.mem_product,
      Finset.mem_Icc]
    refine ⟨fun hne => ⟨?_, hne⟩, fun h => h.2⟩
    have hmem : (i, j) ∈ support (1000 : ℝ) 0 0 ∨ (i, j) ∈ support (1000 : ℝ) (1 / 4) (1 / 4) := by
      by_contra h
      push Not at h
      apply hne
      simp only [disk, if_neg h.1, if_neg h.2]
    rcases hmem with h0 | h1
    · simp only [support, Set.mem_ofPred_eq, sub_zero] at h0
      have hi : (-1000 : ℝ) ≤ (i : ℝ) ∧ (i : ℝ) ≤ 1000 := by
        constructor <;> nlinarith [sq_nonneg (j : ℝ)]
      have hj : (-1000 : ℝ) ≤ (j : ℝ) ∧ (j : ℝ) ≤ 1000 := by
        constructor <;> nlinarith [sq_nonneg (i : ℝ)]
      exact ⟨⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩,
             ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩⟩
    · simp only [support, Set.mem_ofPred_eq] at h1
      have hi1 : (-1001 : ℝ) < (i : ℝ) := by nlinarith [sq_nonneg ((j : ℝ) - 1 / 4)]
      have hi2 : (i : ℝ) < (1001 : ℝ) := by nlinarith [sq_nonneg ((j : ℝ) - 1 / 4)]
      have hj1 : (-1001 : ℝ) < (j : ℝ) := by nlinarith [sq_nonneg ((i : ℝ) - 1 / 4)]
      have hj2 : (j : ℝ) < (1001 : ℝ) := by nlinarith [sq_nonneg ((i : ℝ) - 1 / 4)]
      have hi1' : (-1001 : ℤ) < i := by exact_mod_cast hi1
      have hi2' : i < (1001 : ℤ) := by exact_mod_cast hi2
      have hj1' : (-1001 : ℤ) < j := by exact_mod_cast hj1
      have hj2' : j < (1001 : ℤ) := by exact_mod_cast hj2
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
  rw [heq, Set.ncard_coe_finset]
  exact (changed_entries_1000 F).2

end ChangedEntries1000

end LatticeDisk
