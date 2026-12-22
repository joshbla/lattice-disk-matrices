import Mathlib

/-!
# Lattice disk indicator matrices

Definitions from Section 1 and the start of Section 2 of the paper.
-/

namespace LatticeDisk

/-- The support of the closed lattice disk of radius `ρ` centred at `(a, b)`. -/
def support (ρ a b : ℝ) : Set (ℤ × ℤ) :=
  {p | ((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2 ≤ ρ ^ 2}

open Classical in
/-- The lattice disk indicator matrix `D_ρ(a, b)` over `F`, on the whole lattice. -/
noncomputable def disk (F : Type*) [Zero F] [One F] (ρ a b : ℝ) : Matrix ℤ ℤ F :=
  fun i j => if (i, j) ∈ support ρ a b then 1 else 0

/-- The folded distance set `X_a`. -/
def folded (a : ℝ) : Set ℝ :=
  Set.range fun i : ℤ => |(i : ℝ) - a|

/-- The folded quarter disk `P_{a,b}(ρ)`. -/
def quarterDisk (ρ a b : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ∈ folded a ∧ p.2 ∈ folded b ∧ p.1 ^ 2 + p.2 ^ 2 ≤ ρ ^ 2}

/-- The maximal points of the folded quarter disk under the componentwise order. -/
def corners (ρ a b : ℝ) : Set (ℝ × ℝ) :=
  {p | Maximal (· ∈ quarterDisk ρ a b) p}

end LatticeDisk
