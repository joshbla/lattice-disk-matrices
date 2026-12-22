import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Real.Basic

/-!
# Slope function and fundamental domain

Definitions for Section 3 (`thm:slope` and `thm:slope-consequences`) of `paper/main.tex`:
the fundamental domain `Ω = [0, 1/2]²`, the gap tuples `G_a = (2a, 1 - 2a)` and
`H_b = (2b, 1 - 2b)`, the continuous slope function
`c(a, b) = 4 - ∑_{g ∈ G_a} ∑_{h ∈ H_b} √(g² + h²)`, and Euclidean distance to the corners.
-/

namespace LatticeDisk

/-- The fundamental domain `Ω = [0, 1/2]²`. -/
def Omega : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)

/-- The corner set `{0, 1/2}² ⊆ Ω`. -/
def omegaCorners : Set (ℝ × ℝ) :=
  ({(0 : ℝ), 1 / 2} : Set ℝ) ×ˢ ({(0 : ℝ), 1 / 2} : Set ℝ)

/-- The 2-tuple of successor gaps `G_a = (2a, 1 - 2a)` (with multiplicity). -/
def gapPair (a : ℝ) : Fin 2 → ℝ :=
  ![2 * a, 1 - 2 * a]

/-- The continuous slope function `c(a, b) = 4 - ∑_{g ∈ G_a} ∑_{h ∈ H_b} √(g² + h²)`. -/
noncomputable def slope (a b : ℝ) : ℝ :=
  4 - ∑ i : Fin 2, ∑ j : Fin 2, Real.sqrt ((gapPair a i) ^ 2 + (gapPair b j) ^ 2)

lemma slope_eq (a b : ℝ) :
    slope a b = 4 - (Real.sqrt ((2 * a) ^ 2 + (2 * b) ^ 2) +
      Real.sqrt ((2 * a) ^ 2 + (1 - 2 * b) ^ 2) +
      Real.sqrt ((1 - 2 * a) ^ 2 + (2 * b) ^ 2) +
      Real.sqrt ((1 - 2 * a) ^ 2 + (1 - 2 * b) ^ 2)) := by
  unfold slope gapPair
  simp [Fin.sum_univ_two]
  ring

lemma slope_eq_list_sum (a b : ℝ) :
    slope a b = 4 - (([2 * a, 1 - 2 * a].map fun g =>
      ([2 * b, 1 - 2 * b].map fun h => Real.sqrt (g ^ 2 + h ^ 2)).sum).sum) := by
  rw [slope_eq]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  ring

lemma slope_symm_fst (a b : ℝ) : slope (1 / 2 - a) b = slope a b := by
  rw [slope_eq, slope_eq]
  have h1 : 2 * (1 / 2 - a) = 1 - 2 * a := by ring
  have h2 : 1 - 2 * (1 / 2 - a) = 2 * a := by ring
  rw [h2, h1]
  ring

lemma slope_symm_snd (a b : ℝ) : slope a (1 / 2 - b) = slope a b := by
  rw [slope_eq, slope_eq]
  have h1 : 2 * (1 / 2 - b) = 1 - 2 * b := by ring
  have h2 : 1 - 2 * (1 / 2 - b) = 2 * b := by ring
  rw [h2, h1]
  ring

lemma slope_swap (a b : ℝ) : slope b a = slope a b := by
  rw [slope_eq, slope_eq]
  have h1 : (2 * b) ^ 2 + (2 * a) ^ 2 = (2 * a) ^ 2 + (2 * b) ^ 2 := by ring
  have h2 : (2 * b) ^ 2 + (1 - 2 * a) ^ 2 = (1 - 2 * a) ^ 2 + (2 * b) ^ 2 := by ring
  have h3 : (1 - 2 * b) ^ 2 + (2 * a) ^ 2 = (2 * a) ^ 2 + (1 - 2 * b) ^ 2 := by ring
  have h4 : (1 - 2 * b) ^ 2 + (1 - 2 * a) ^ 2 = (1 - 2 * a) ^ 2 + (1 - 2 * b) ^ 2 := by ring
  rw [h1, h2, h3, h4]
  ring

lemma continuous_slope : Continuous (fun p : ℝ × ℝ => slope p.1 p.2) := by
  have h : (fun p : ℝ × ℝ => slope p.1 p.2) = fun p =>
      4 - (Real.sqrt ((2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
        Real.sqrt ((2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1) ^ 2 + (2 * p.2) ^ 2) +
        Real.sqrt ((1 - 2 * p.1) ^ 2 + (1 - 2 * p.2) ^ 2)) := by
    ext p; exact slope_eq p.1 p.2
  rw [h]
  fun_prop

lemma sqrt_eight_eq : Real.sqrt 8 = 2 * Real.sqrt 2 := by
  have h : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
  rw [h, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

lemma slope_quarter : slope (1 / 4) (1 / 4) = 4 - Real.sqrt 8 := by
  rw [slope_eq, sqrt_eight_eq]
  have h : (2 * ((1 : ℝ) / 4)) ^ 2 + (2 * ((1 : ℝ) / 4)) ^ 2 = 1 / 2 := by norm_num
  have h1 : 1 - 2 * ((1 : ℝ) / 4) = 2 * ((1 : ℝ) / 4) := by norm_num
  rw [h1, h]
  have hsq : Real.sqrt (1 / 2 : ℝ) = Real.sqrt 2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have h2 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
  rw [hsq]
  ring

lemma slope_zero_zero : slope 0 0 = 2 - Real.sqrt 2 := by
  rw [slope_eq]
  have h0 : Real.sqrt ((2 * (0 : ℝ)) ^ 2 + (2 * (0 : ℝ)) ^ 2) = 0 := by norm_num
  have h1 : Real.sqrt ((2 * (0 : ℝ)) ^ 2 + (1 - 2 * (0 : ℝ)) ^ 2) = 1 := by norm_num
  have h2 : Real.sqrt ((1 - 2 * (0 : ℝ)) ^ 2 + (2 * (0 : ℝ)) ^ 2) = 1 := by norm_num
  have h3 : Real.sqrt ((1 - 2 * (0 : ℝ)) ^ 2 + (1 - 2 * (0 : ℝ)) ^ 2) = Real.sqrt 2 := by
    congr 1; norm_num
  rw [h0, h1, h2, h3]
  ring

lemma slope_of_mem_omegaCorners {a b : ℝ} (h : (a, b) ∈ omegaCorners) :
    slope a b = 2 - Real.sqrt 2 := by
  rcases h with ⟨ha, hb⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact slope_zero_zero
  · rw [← slope_symm_snd, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, slope_zero_zero]
  · rw [← slope_symm_fst, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num, slope_zero_zero]
  · rw [← slope_symm_fst, ← slope_symm_snd, show (1 / 2 : ℝ) - 1 / 2 = 0 by norm_num,
      slope_zero_zero]

lemma slope_edge_zero {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    slope a 0 = 3 - Real.sqrt (1 + 4 * a ^ 2) - Real.sqrt (1 + (1 - 2 * a) ^ 2) := by
  rw [slope_eq]
  have h1 : Real.sqrt ((2 * a) ^ 2 + (2 * (0 : ℝ)) ^ 2) = 2 * a := by
    rw [show (2 * a) ^ 2 + (2 * (0 : ℝ)) ^ 2 = (2 * a) ^ 2 by ring,
      Real.sqrt_sq (by linarith [ha.1])]
  have h2 : Real.sqrt ((1 - 2 * a) ^ 2 + (2 * (0 : ℝ)) ^ 2) = 1 - 2 * a := by
    rw [show (1 - 2 * a) ^ 2 + (2 * (0 : ℝ)) ^ 2 = (1 - 2 * a) ^ 2 by ring,
      Real.sqrt_sq (by linarith [ha.2])]
  have h3 : (2 * a) ^ 2 + (1 - 2 * (0 : ℝ)) ^ 2 = 1 + 4 * a ^ 2 := by ring
  have h4 : (1 - 2 * a) ^ 2 + (1 - 2 * (0 : ℝ)) ^ 2 = 1 + (1 - 2 * a) ^ 2 := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Euclidean distance on `ℝ × ℝ`. -/
noncomputable def euclidDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

lemma euclidDist_nonneg (p q : ℝ × ℝ) : 0 ≤ euclidDist p q :=
  Real.sqrt_nonneg _

lemma euclidDist_comm (p q : ℝ × ℝ) : euclidDist p q = euclidDist q p := by
  unfold euclidDist; congr 1; ring

/-- Euclidean distance from `(a, b)` to the corner set `{0, 1/2}²`. -/
noncomputable def distToCorners (a b : ℝ) : ℝ :=
  min (min (euclidDist (a, b) (0, 0)) (euclidDist (a, b) (0, 1 / 2)))
      (min (euclidDist (a, b) (1 / 2, 0)) (euclidDist (a, b) (1 / 2, 1 / 2)))

lemma distToCorners_eq_sInf (a b : ℝ) :
    distToCorners a b = sInf (euclidDist (a, b) '' omegaCorners) := by
  have hset : euclidDist (a, b) '' omegaCorners =
      {euclidDist (a, b) (0, 0), euclidDist (a, b) (0, 1 / 2),
       euclidDist (a, b) (1 / 2, 0), euclidDist (a, b) (1 / 2, 1 / 2)} := by
    ext r
    simp only [Set.mem_image, omegaCorners, Set.mem_prod, Set.mem_insert_iff,
      Set.mem_singleton_iff, Prod.exists]
    constructor
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    · rintro (rfl | rfl | rfl | rfl)
      · exact ⟨0, 0, ⟨Or.inl rfl, Or.inl rfl⟩, rfl⟩
      · exact ⟨0, 1 / 2, ⟨Or.inl rfl, Or.inr rfl⟩, rfl⟩
      · exact ⟨1 / 2, 0, ⟨Or.inr rfl, Or.inl rfl⟩, rfl⟩
      · exact ⟨1 / 2, 1 / 2, ⟨Or.inr rfl, Or.inr rfl⟩, rfl⟩
  rw [hset]
  have h1 : sInf ({euclidDist (a, b) (0, 0), euclidDist (a, b) (0, 1 / 2),
      euclidDist (a, b) (1 / 2, 0), euclidDist (a, b) (1 / 2, 1 / 2)} : Set ℝ) =
      min (euclidDist (a, b) (0, 0))
        (min (euclidDist (a, b) (0, 1 / 2))
          (min (euclidDist (a, b) (1 / 2, 0)) (euclidDist (a, b) (1 / 2, 1 / 2)))) := by
    rw [csInf_insert (by simp) (by simp), csInf_insert (by simp) (by simp),
      csInf_insert (by simp) (by simp), csInf_singleton]
  rw [h1, distToCorners, min_assoc]

lemma distToCorners_eq_min_coords {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    distToCorners a b = Real.sqrt ((min a (1 / 2 - a)) ^ 2 + (min b (1 / 2 - b)) ^ 2) := by
  have ha0 : 0 ≤ min a (1 / 2 - a) := le_min ha.1 (by linarith [ha.2])
  have hb0 : 0 ≤ min b (1 / 2 - b) := le_min hb.1 (by linarith [hb.2])
  have ha_sq : (min a (1 / 2 - a)) ^ 2 = min (a ^ 2) ((a - 1 / 2) ^ 2) := by
    rcases le_total a (1 / 2 - a) with h | h
    · rw [min_eq_left h, min_eq_left (by nlinarith [ha.1])]
    · rw [min_eq_right h, min_eq_right (by nlinarith [ha.2])]; ring
  have hb_sq : (min b (1 / 2 - b)) ^ 2 = min (b ^ 2) ((b - 1 / 2) ^ 2) := by
    rcases le_total b (1 / 2 - b) with h | h
    · rw [min_eq_left h, min_eq_left (by nlinarith [hb.1])]
    · rw [min_eq_right h, min_eq_right (by nlinarith [hb.2])]; ring
  have hmono : Monotone Real.sqrt := fun _ _ h => Real.sqrt_le_sqrt h
  unfold distToCorners euclidDist
  simp only [sub_zero]
  rw [← hmono.map_min, ← hmono.map_min, ← hmono.map_min, ha_sq, hb_sq]
  congr 1
  rw [← add_min, ← add_min, ← min_add]

end LatticeDisk
