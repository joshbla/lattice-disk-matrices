import LatticeDisk.Claims.Evaluate
import LatticeDisk.Slope.Def

/-!
# The rank-map figure

The `40 × 40` grid of cell centres over `[0, 1/2]²` at radius `40`: the rank lies between `24` and
`47`, attains both, and is within `7` of `40 c(a, b)`.
-/

namespace LatticeDisk

namespace RankMap

open Eval

/-- The centre of the `i`-th of `40` cells of `[0, 1/2]`. -/
noncomputable def centre (i : Fin 40) : ℝ := (2 * (i : ℕ) + 1) / 160

/-- The rank at the centre of a cell. -/
def cellRank (i j : ℕ) : ℕ := rankEval (6400 ^ 2) 160 (2 * i + 1) (2 * j + 1) 82

lemma eRank_eq_cellRank (F : Type*) [Field F] (i j : Fin 40) :
    (disk F 40 (centre i) (centre j)).eRank = cellRank i j := by
  have h := eRank_disk_eq_rankEval F (N := 6400 ^ 2) (Q := 160) (p := 2 * i + 1) (q := 2 * j + 1)
    (n := 82) (ρ := 40) (by norm_num) (by omega) (by omega) (by norm_num) (by norm_num)
  simpa [centre, cellRank] using h

/-- Twelve Newton steps from `2048`, an approximation to `√n`. -/
def root (n : ℕ) : ℕ → ℕ
  | 0 => 2048
  | k + 1 => let x := root n k; (x + n / x) / 2

/-- `s ≤ 16 √n < s + 1`. -/
def isRoot (s n : ℕ) : Bool := Nat.ble (s * s) (256 * n) && Nat.ble (256 * n + 1) ((s + 1) * (s + 1))

/-- With `S / 32` the sum of the four square roots, up to `4 / 32`: `|rank - 160 + S / 32| < 7`. -/
def closeCheck (r p q : ℕ) : Bool :=
  let n1 := p ^ 2 + q ^ 2
  let n2 := p ^ 2 + (80 - q) ^ 2
  let n3 := (80 - p) ^ 2 + q ^ 2
  let n4 := (80 - p) ^ 2 + (80 - q) ^ 2
  let s1 := root (256 * n1) 12
  let s2 := root (256 * n2) 12
  let s3 := root (256 * n3) 12
  let s4 := root (256 * n4) 12
  isRoot s1 n1 && isRoot s2 n2 && isRoot s3 n3 && isRoot s4 n4 &&
    Nat.ble (32 * r + (s1 + s2 + s3 + s4) + 4) (32 * 167) &&
    Nat.ble (32 * 153 + 1) (32 * r + (s1 + s2 + s3 + s4))

def cellCheck (i j : ℕ) : Bool :=
  let r := cellRank i j
  Nat.ble 24 r && Nat.ble r 47 && closeCheck r (2 * i + 1) (2 * j + 1)

lemma isRoot_spec {s n : ℕ} (h : isRoot s n = true) :
    (s : ℝ) ≤ 16 * Real.sqrt n ∧ 16 * Real.sqrt n < s + 1 := by
  rw [isRoot, Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1
  have h2 := Nat.le_of_ble_eq_true h.2
  have h1' : (s : ℝ) * s ≤ 256 * n := by exact_mod_cast h1
  have h2' : (256 : ℝ) * n + 1 ≤ (s + 1) * (s + 1) := by exact_mod_cast h2
  have h3 : 0 ≤ Real.sqrt n := Real.sqrt_nonneg _
  have h4 : Real.sqrt n ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  constructor
  · nlinarith [Nat.cast_nonneg (α := ℝ) s]
  · nlinarith [Nat.cast_nonneg (α := ℝ) s]

/-- Every cell passes the check. -/
lemma cellCheck_all : ∀ i j : Fin 40, cellCheck i j = true := by
  have h : ((List.range 40).all fun i => (List.range 40).all fun j => cellCheck i j) = true := by
    decide +kernel
  intro i j
  rw [List.all_eq_true] at h
  have := h i (List.mem_range.2 i.2)
  rw [List.all_eq_true] at this
  exact this j (List.mem_range.2 j.2)

lemma forty_mul_slope {p q : ℕ} (hp : p ≤ 80) (hq : q ≤ 80) :
    40 * slope (p / 160) (q / 160) = 160 - (Real.sqrt ((p ^ 2 + q ^ 2 : ℕ) : ℝ) +
      Real.sqrt ((p ^ 2 + (80 - q) ^ 2 : ℕ) : ℝ) + Real.sqrt (((80 - p) ^ 2 + q ^ 2 : ℕ) : ℝ) +
      Real.sqrt (((80 - p) ^ 2 + (80 - q) ^ 2 : ℕ) : ℝ)) / 2 := by
  have key : ∀ x y : ℝ, Real.sqrt ((x / 80) ^ 2 + (y / 80) ^ 2) = Real.sqrt (x ^ 2 + y ^ 2) / 80 := by
    intro x y
    rw [show (x / 80) ^ 2 + (y / 80) ^ 2 = (x ^ 2 + y ^ 2) / 80 ^ 2 by ring,
      Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num)]
  rw [slope_eq]
  push_cast [Nat.cast_sub hp, Nat.cast_sub hq]
  rw [show 2 * ((p : ℝ) / 160) = p / 80 by ring, show 2 * ((q : ℝ) / 160) = q / 80 by ring,
    show 1 - (p : ℝ) / 80 = (80 - p) / 80 by ring, show 1 - (q : ℝ) / 80 = (80 - q) / 80 by ring,
    key, key, key, key]
  ring

end RankMap

open RankMap in
/-- The caption of the rank-map figure: over the `40 × 40` grid of cell centres
`((2i + 1)/160, (2j + 1)/160)` the least rank at `R = 40` is `24`, the greatest is `47`, and the rank
always differs from `40 c(a, b)` by less than `7`. -/
theorem rank_map (F : Type*) [Field F] :
    IsLeast (Set.range fun x : Fin 40 × Fin 40 => (disk F 40 (centre x.1) (centre x.2)).eRank) 24 ∧
    IsGreatest (Set.range fun x : Fin 40 × Fin 40 => (disk F 40 (centre x.1) (centre x.2)).eRank)
      47 ∧
    ∀ i j : Fin 40, |((disk F 40 (centre i) (centre j)).eRank.toNat : ℝ) -
      40 * slope (centre i) (centre j)| < 7 := by
  have hb : ∀ i j : Fin 40, 24 ≤ cellRank i j ∧ cellRank i j ≤ 47 := by
    intro i j
    have h := cellCheck_all i j
    simp only [cellCheck, Bool.and_eq_true] at h
    exact ⟨Nat.le_of_ble_eq_true h.1.1, Nat.le_of_ble_eq_true h.1.2⟩
  refine ⟨⟨⟨(38, 38), ?_⟩, ?_⟩, ⟨⟨(15, 20), ?_⟩, ?_⟩, fun i j => ?_⟩
  · simp only [eRank_eq_cellRank]
    exact congrArg Nat.cast (show cellRank 38 38 = 24 by decide +kernel)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [eRank_eq_cellRank]
    exact_mod_cast (hb i j).1
  · simp only [eRank_eq_cellRank]
    exact congrArg Nat.cast (show cellRank 15 20 = 47 by decide +kernel)
  · rintro _ ⟨⟨i, j⟩, rfl⟩
    simp only [eRank_eq_cellRank]
    exact_mod_cast (hb i j).2
  · have h := cellCheck_all i j
    simp only [cellCheck, closeCheck, Bool.and_eq_true] at h
    obtain ⟨-, ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    have h5 := Nat.le_of_ble_eq_true h5
    have h6 := Nat.le_of_ble_eq_true h6
    have h1 := isRoot_spec h1
    have h2 := isRoot_spec h2
    have h3 := isRoot_spec h3
    have h4 := isRoot_spec h4
    have hs := forty_mul_slope (p := 2 * i + 1) (q := 2 * j + 1) (by omega) (by omega)
    have hc : ∀ i : Fin 40, centre i = ((2 * (i : ℕ) + 1 : ℕ) : ℝ) / 160 := fun i => by
      simp [centre]
    rw [eRank_eq_cellRank, ENat.toNat_natCast, hc, hc, hs]
    have h5' := (Nat.cast_le (α := ℝ)).2 h5
    have h6' := (Nat.cast_le (α := ℝ)).2 h6
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one] at h5' h6'
    rw [abs_lt]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2, h4.1, h4.2]

end LatticeDisk
