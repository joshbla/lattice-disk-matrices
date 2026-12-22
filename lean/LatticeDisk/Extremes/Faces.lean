import LatticeDisk.Extremes.Sorted

/-!
# Faces of the circle arrangement (`prop:faces`)

For fixed integer `R ≥ 1`, the circles `C_p = {z ∈ ℝ² : ‖z - p‖₂ = R}` (`p ∈ ℤ²`) decompose
`Ω = [0, 1/2]²` into vertices, open `1`-faces (open circular arcs in `(0, 1/2)²` and open
boundary segments of `∂Ω`), and open `2`-cells.

Proves `prop:faces`:
- (a) `(1/2, 1/2)`, `(0, 1/2)`, `(1/2, 0)`, and `(1/4, 1/4)` lie on no circle `C_p` and
  therefore lie in open `2`-cells of the circle arrangement in `ℝ²`.
- (b) Every open `1`-face of the arrangement in `Ω` has the exact same lattice-point set
  (and hence the same matrix `D_R` and rank over every field) as an adjacent open `2`-cell.
- (c) For `R ≥ 3`, no centre `(a, b) ∈ ∂Ω` attains the maximum rank `4R - m`; for `R ∈ {1, 2}`,
  the unique point on `∂Ω` attaining `4R - m` is `(0, 0)`.
-/

namespace LatticeDisk

section ArrangementDefs

/-- The circle `C_p = {z ∈ ℝ² : (p₁ - z₁)² + (p₂ - z₂)² = R²}`. -/
def circle (R : ℕ) (p : ℤ × ℤ) : Set (ℝ × ℝ) :=
  {z | ((p.1 : ℝ) - z.1) ^ 2 + ((p.2 : ℝ) - z.2) ^ 2 = (R : ℝ) ^ 2}

/-- The union of all arrangement circles `⋃_{p ∈ ℤ²} C_p`. -/
def circleUnion (R : ℕ) : Set (ℝ × ℝ) :=
  ⋃ p : ℤ × ℤ, circle R p

/-- The fundamental square `Ω = [0, 1/2]²`. -/
def omega : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) (1 / 2)

/-- The open interior `(0, 1/2)²` of `Ω`. -/
def omegaInt : Set (ℝ × ℝ) :=
  Set.Ioo (0 : ℝ) (1 / 2) ×ˢ Set.Ioo (0 : ℝ) (1 / 2)

/-- The boundary `∂Ω = Ω \ (0, 1/2)²`. -/
def omegaBoundary : Set (ℝ × ℝ) :=
  omega \ omegaInt

/-- The four open boundary edges of `∂Ω`. -/
def isOmegaOpenEdge (E : Set (ℝ × ℝ)) : Prop :=
  E = ({(0 : ℝ)} ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) ∨
  E = ({(1 / 2 : ℝ)} ×ˢ Set.Ioo (0 : ℝ) (1 / 2)) ∨
  E = (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ {(0 : ℝ)}) ∨
  E = (Set.Ioo (0 : ℝ) (1 / 2) ×ˢ {(1 / 2 : ℝ)})

/-- An open `2`-cell of the circle arrangement in `ℝ²`. -/
def isOpenCellR2 (R : ℕ) (F : Set (ℝ × ℝ)) : Prop :=
  ∃ z ∈ (circleUnion R)ᶜ, F = connectedComponentIn (circleUnion R)ᶜ z

/-- An open `2`-cell of the circle arrangement in `Ω`. -/
def isOpenCellOmega (R : ℕ) (F : Set (ℝ × ℝ)) : Prop :=
  ∃ z ∈ omegaInt \ circleUnion R, F = connectedComponentIn (omegaInt \ circleUnion R) z

/-- An open circular arc (`1`-face in `(0, 1/2)²`): a connected component of
`C_p ∩ (0, 1/2)² \ ⋃_{q ≠ p} C_q`. -/
def isOpenArc (R : ℕ) (e : Set (ℝ × ℝ)) : Prop :=
  ∃ p : ℤ × ℤ, ∃ z ∈ (circle R p ∩ omegaInt) \ (⋃ q ≠ p, circle R q),
    e = connectedComponentIn ((circle R p ∩ omegaInt) \ (⋃ q ≠ p, circle R q)) z

/-- An open boundary segment (`1`-face in `∂Ω`): a connected component of `E \ ⋃_q C_q`
where `E` is one of the four open edges of `∂Ω`. -/
def isOpenBoundarySeg (R : ℕ) (e : Set (ℝ × ℝ)) : Prop :=
  ∃ E : Set (ℝ × ℝ), isOmegaOpenEdge E ∧ ∃ z ∈ E \ circleUnion R,
    e = connectedComponentIn (E \ circleUnion R) z

/-- An open `1`-face of the arrangement in `Ω`. -/
def isOpenOneFace (R : ℕ) (e : Set (ℝ × ℝ)) : Prop :=
  isOpenArc R e ∨ isOpenBoundarySeg R e

end ArrangementDefs

section LocalStability

/-- Local finiteness and sign stability: if `z₀` lies on no circle `C_q` for `q ∈ S`,
then on a sufficiently small open ball around `z₀`, no point lies on any `C_q` (`q ∈ S`)
and membership of every `q ∈ S` in `support R z.1 z.2` is constant. -/
lemma exists_ball_stable (R : ℕ) (S : Set (ℤ × ℤ)) (z₀ : ℝ × ℝ)
    (hz₀ : ∀ q ∈ S, z₀ ∉ circle R q) :
    ∃ ε > 0, ∀ z ∈ Metric.ball z₀ ε, ∀ q ∈ S,
      z ∉ circle R q ∧ (q ∈ support (R : ℝ) z.1 z.2 ↔ q ∈ support (R : ℝ) z₀.1 z₀.2) := by
  classical
  -- All lattice points within distance `R + 2` in each coordinate of `z₀` form a finite set
  let I1 : Finset ℤ := Finset.Icc ⌈z₀.1 - ((R : ℝ) + 2)⌉ ⌊z₀.1 + ((R : ℝ) + 2)⌋
  let I2 : Finset ℤ := Finset.Icc ⌈z₀.2 - ((R : ℝ) + 2)⌉ ⌊z₀.2 + ((R : ℝ) + 2)⌋
  let B : Finset (ℤ × ℤ) := I1 ×ˢ I2
  have hout : ∀ z ∈ Metric.ball z₀ 1, ∀ q : ℤ × ℤ, q ∉ B →
      (R : ℝ) ^ 2 < ((q.1 : ℝ) - z.1) ^ 2 + ((q.2 : ℝ) - z.2) ^ 2 := by
    intro z hz q hq
    have hdist : max |z.1 - z₀.1| |z.2 - z₀.2| < 1 := by
      simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hz
    have hdz1 : |z.1 - z₀.1| < 1 := lt_of_le_of_lt (le_max_left _ _) hdist
    have hdz2 : |z.2 - z₀.2| < 1 := lt_of_le_of_lt (le_max_right _ _) hdist
    have hdz1' := abs_lt.1 hdz1
    have hdz2' := abs_lt.1 hdz2
    simp only [B, I1, I2, Finset.mem_product, Finset.mem_Icc, not_and_or, not_le] at hq
    have hR0 : (0 : ℝ) ≤ (R : ℝ) := Nat.cast_nonneg R
    rcases hq with (h1 | h1) | (h2 | h2)
    · have hlt : (q.1 : ℝ) < z₀.1 - ((R : ℝ) + 2) := by
        by_contra! hge; exact absurd (Int.ceil_le.2 hge) (not_le.2 h1)
      have : (R : ℝ) + 1 < z.1 - (q.1 : ℝ) := by linarith
      nlinarith [sq_nonneg ((q.2 : ℝ) - z.2)]
    · have hgt : z₀.1 + ((R : ℝ) + 2) < (q.1 : ℝ) := by
        by_contra! hle; exact absurd (Int.le_floor.2 hle) (not_le.2 h1)
      have : (R : ℝ) + 1 < (q.1 : ℝ) - z.1 := by linarith
      nlinarith [sq_nonneg ((q.2 : ℝ) - z.2)]
    · have hlt : (q.2 : ℝ) < z₀.2 - ((R : ℝ) + 2) := by
        by_contra! hge; exact absurd (Int.ceil_le.2 hge) (not_le.2 h2)
      have : (R : ℝ) + 1 < z.2 - (q.2 : ℝ) := by linarith
      nlinarith [sq_nonneg ((q.1 : ℝ) - z.1)]
    · have hgt : z₀.2 + ((R : ℝ) + 2) < (q.2 : ℝ) := by
        by_contra! hle; exact absurd (Int.le_floor.2 hle) (not_le.2 h2)
      have : (R : ℝ) + 1 < (q.2 : ℝ) - z.2 := by linarith
      nlinarith [sq_nonneg ((q.1 : ℝ) - z.1)]
  -- For each `q ∈ B ∩ S`, continuity gives a positive radius where the sign is unchanged
  let BS : Finset (ℤ × ℤ) := B.filter (· ∈ S)
  have hq_ball : ∀ q ∈ BS, ∃ δ > 0, ∀ z ∈ Metric.ball z₀ δ,
      z ∉ circle R q ∧ (q ∈ support (R : ℝ) z.1 z.2 ↔ q ∈ support (R : ℝ) z₀.1 z₀.2) := by
    intro q hq
    have hqS : q ∈ S := (Finset.mem_filter.1 hq).2
    have hne : ((q.1 : ℝ) - z₀.1) ^ 2 + ((q.2 : ℝ) - z₀.2) ^ 2 ≠ (R : ℝ) ^ 2 := hz₀ q hqS
    let f : ℝ × ℝ → ℝ := fun z => ((q.1 : ℝ) - z.1) ^ 2 + ((q.2 : ℝ) - z.2) ^ 2 - (R : ℝ) ^ 2
    have hf_cont : Continuous f := by fun_prop
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hopen : IsOpen (f ⁻¹' Set.Iio 0) := isOpen_Iio.preimage hf_cont
      have hmem : z₀ ∈ f ⁻¹' Set.Iio 0 := by simp [f]; linarith
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen z₀ hmem
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have hfz : f z < 0 := hsub hz
      simp only [f] at hfz
      refine ⟨by simp only [circle, Set.mem_ofPred_eq]; linarith, ?_⟩
      simp only [support, Set.mem_ofPred_eq]
      exact ⟨fun _ => hlt.le, fun _ => by linarith⟩
    · have hopen : IsOpen (f ⁻¹' Set.Ioi 0) := isOpen_Ioi.preimage hf_cont
      have hmem : z₀ ∈ f ⁻¹' Set.Ioi 0 := by simp [f]; linarith
      obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.1 hopen z₀ hmem
      refine ⟨δ, hδ, fun z hz => ?_⟩
      have hfz : 0 < f z := hsub hz
      simp only [f] at hfz
      refine ⟨by simp only [circle, Set.mem_ofPred_eq]; linarith, ?_⟩
      simp only [support, Set.mem_ofPred_eq]
      exact ⟨fun h => absurd h (not_le.2 (by linarith)), fun h => absurd h (not_le.2 hgt)⟩
  choose δ hδ_pos hδ_prop using hq_ball
  let radii : Finset ℝ := insert 1 (BS.attach.image fun q => δ q.1 q.2)
  have hradii_ne : radii.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  set ε : ℝ := radii.min' hradii_ne
  have hε_pos : 0 < ε := by
    have hm := Finset.min'_mem radii hradii_ne
    simp only [radii, Finset.mem_insert, Finset.mem_image, Finset.mem_attach, true_and,
      Subtype.exists] at hm
    rcases hm with h1 | ⟨q, hq, hqeq⟩
    · linarith
    · change 0 < radii.min' hradii_ne
      rw [← hqeq]; exact hδ_pos q hq
  have hε_le1 : ε ≤ 1 := Finset.min'_le radii 1 (Finset.mem_insert_self _ _)
  refine ⟨ε, hε_pos, fun z hz q hqS => ?_⟩
  by_cases hqB : q ∈ B
  · have hqBS : q ∈ BS := Finset.mem_filter.2 ⟨hqB, hqS⟩
    have hε_le : ε ≤ δ q hqBS :=
      Finset.min'_le radii _ (Finset.mem_insert_of_mem
        (Finset.mem_image.2 ⟨⟨q, hqBS⟩, Finset.mem_attach _ _, rfl⟩))
    exact hδ_prop q hqBS z (Metric.ball_subset_ball hε_le hz)
  · have hz1 : z ∈ Metric.ball z₀ 1 := Metric.ball_subset_ball hε_le1 hz
    have hz01 : z₀ ∈ Metric.ball z₀ 1 := Metric.mem_ball_self zero_lt_one
    have hgt1 := hout z hz1 q hqB
    have hgt0 := hout z₀ hz01 q hqB
    refine ⟨by simp only [circle, Set.mem_ofPred_eq]; linarith, ?_⟩
    simp only [support, Set.mem_ofPred_eq]
    exact ⟨fun h => absurd h (not_le.2 hgt1), fun h => absurd h (not_le.2 hgt0)⟩

lemma isClosed_circleUnion (R : ℕ) : IsClosed (circleUnion R) := by
  rw [← isOpen_compl_iff, Metric.isOpen_iff]
  intro z₀ hz₀
  have hnot : ∀ q ∈ (Set.univ : Set (ℤ × ℤ)), z₀ ∉ circle R q := fun q _ hq =>
    hz₀ (Set.mem_iUnion.2 ⟨q, hq⟩)
  obtain ⟨ε, hε, hstab⟩ := exists_ball_stable R Set.univ z₀ hnot
  refine ⟨ε, hε, fun z hz hmem => ?_⟩
  obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hmem
  exact (hstab z hz q trivial).1 hq

lemma isOpen_omegaInt : IsOpen omegaInt :=
  isOpen_Ioo.prod isOpen_Ioo

lemma isOpen_openCellR2 {R : ℕ} {F : Set (ℝ × ℝ)} (hF : isOpenCellR2 R F) : IsOpen F := by
  obtain ⟨z, -, rfl⟩ := hF
  exact (isClosed_circleUnion R).isOpen_compl.connectedComponentIn

lemma isOpen_openCellOmega {R : ℕ} {F : Set (ℝ × ℝ)} (hF : isOpenCellOmega R F) : IsOpen F := by
  obtain ⟨z, -, rfl⟩ := hF
  exact (isOpen_omegaInt.sdiff (isClosed_circleUnion R)).connectedComponentIn

/-- `support R z.1 z.2` is constant on any connected subset of `(circleUnion R)ᶜ`. -/
lemma support_const_on_connected {R : ℕ} {C : Set (ℝ × ℝ)}
    (hC_conn : IsConnected C) (hC_sub : C ⊆ (circleUnion R)ᶜ) :
    ∀ z ∈ C, ∀ w ∈ C, support (R : ℝ) z.1 z.2 = support (R : ℝ) w.1 w.2 := by
  intro z hz
  set U : Set (ℝ × ℝ) := {w ∈ C | support (R : ℝ) w.1 w.2 = support (R : ℝ) z.1 z.2}
  set V : Set (ℝ × ℝ) := {w ∈ C | support (R : ℝ) w.1 w.2 ≠ support (R : ℝ) z.1 z.2}
  have hloc : ∀ w ∈ C, ∃ ε > 0, ∀ w' ∈ Metric.ball w ε,
      support (R : ℝ) w'.1 w'.2 = support (R : ℝ) w.1 w.2 := by
    intro w hw
    have hnot : ∀ q ∈ (Set.univ : Set (ℤ × ℤ)), w ∉ circle R q := fun q _ hq =>
      hC_sub hw (Set.mem_iUnion.2 ⟨q, hq⟩)
    obtain ⟨ε, hε, hstab⟩ := exists_ball_stable R Set.univ w hnot
    refine ⟨ε, hε, fun w' hw' => ?_⟩
    ext q
    exact (hstab w' hw' q trivial).2
  let O1 : Set (ℝ × ℝ) := ⋃ (w : C) (_ : support (R : ℝ) w.1.1 w.1.2 = support (R : ℝ) z.1 z.2),
    Metric.ball w.1 (hloc w.1 w.2).choose
  let O2 : Set (ℝ × ℝ) := ⋃ (w : C) (_ : support (R : ℝ) w.1.1 w.1.2 ≠ support (R : ℝ) z.1 z.2),
    Metric.ball w.1 (hloc w.1 w.2).choose
  have hO1_open : IsOpen O1 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hO2_open : IsOpen O2 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hcov : C ⊆ O1 ∪ O2 := by
    intro w hw
    have hpos := (hloc w hw).choose_spec.1
    by_cases heq : support (R : ℝ) w.1 w.2 = support (R : ℝ) z.1 z.2
    · exact Or.inl (Set.mem_iUnion₂.2 ⟨⟨w, hw⟩, heq, Metric.mem_ball_self hpos⟩)
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨⟨w, hw⟩, heq, Metric.mem_ball_self hpos⟩)
  have hdisj : C ∩ (O1 ∩ O2) = ∅ := by
    ext w
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    obtain ⟨⟨w1, hw1⟩, heq1, hb1⟩ := Set.mem_iUnion₂.1 h1
    obtain ⟨⟨w2, hw2⟩, hne2, hb2⟩ := Set.mem_iUnion₂.1 h2
    have s1 := (hloc w1 hw1).choose_spec.2 w hb1
    have s2 := (hloc w2 hw2).choose_spec.2 w hb2
    exact hne2 (s2.symm.trans (s1.trans heq1))
  have h1ne : (C ∩ O1).Nonempty :=
    ⟨z, hz, Set.mem_iUnion₂.2 ⟨⟨z, hz⟩, rfl, Metric.mem_ball_self (hloc z hz).choose_spec.1⟩⟩
  intro w hw
  by_contra hne
  have h2ne : (C ∩ O2).Nonempty :=
    ⟨w, hw, Set.mem_iUnion₂.2 ⟨⟨w, hw⟩, Ne.symm hne, Metric.mem_ball_self (hloc w hw).choose_spec.1⟩⟩
  have hne_inter := hC_conn.isPreconnected O1 O2 hO1_open hO2_open hcov h1ne h2ne
  obtain ⟨x, hxC, hx1, hx2⟩ := hne_inter
  have hx_mem : x ∈ C ∩ (O1 ∩ O2) := ⟨hxC, hx1, hx2⟩
  rw [hdisj] at hx_mem
  exact hx_mem

/-- `support R z.1 z.2` is constant on every open `2`-cell of the arrangement in `ℝ²`. -/
lemma support_const_on_openCellR2 {R : ℕ} {F : Set (ℝ × ℝ)} (hF : isOpenCellR2 R F) :
    ∀ z ∈ F, ∀ w ∈ F, support (R : ℝ) z.1 z.2 = support (R : ℝ) w.1 w.2 := by
  obtain ⟨z₀, hz₀, rfl⟩ := hF
  exact support_const_on_connected (isConnected_connectedComponentIn_iff.2 hz₀)
    (connectedComponentIn_subset _ _)

/-- `support R z.1 z.2` is constant on every open `2`-cell of the arrangement in `Ω`. -/
lemma support_const_on_openCellOmega {R : ℕ} {F : Set (ℝ × ℝ)} (hF : isOpenCellOmega R F) :
    ∀ z ∈ F, ∀ w ∈ F, support (R : ℝ) z.1 z.2 = support (R : ℝ) w.1 w.2 := by
  obtain ⟨z₀, hz₀, rfl⟩ := hF
  exact support_const_on_connected (isConnected_connectedComponentIn_iff.2 hz₀)
    (fun _ hx => (connectedComponentIn_subset _ _ hx).2)

end LocalStability

section PropFaces

/-- `prop:faces`(a): `(1/2, 1/2)`, `(0, 1/2)`, `(1/2, 0)`, and `(1/4, 1/4)` lie on no circle `C_p`
(`p ∈ ℤ²`), and hence each lies in an open `2`-cell of the circle arrangement in `ℝ²`. -/
theorem special_centres_not_on_circle {R : ℕ} (_hR : 1 ≤ R) (p : ℤ × ℤ) :
    ((1 / 2 : ℝ), (1 / 2 : ℝ)) ∉ circle R p ∧
    ((0 : ℝ), (1 / 2 : ℝ)) ∉ circle R p ∧
    ((1 / 2 : ℝ), (0 : ℝ)) ∉ circle R p ∧
    ((1 / 4 : ℝ), (1 / 4 : ℝ)) ∉ circle R p := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    simp only [circle, Set.mem_ofPred_eq] at h
    have hint : (2 * p.1 - 1) ^ 2 + (2 * p.2 - 1) ^ 2 = 4 * (R : ℤ) ^ 2 := by
      have : ((2 * p.1 - 1 : ℤ) : ℝ) ^ 2 + ((2 * p.2 - 1 : ℤ) : ℝ) ^ 2 = ((4 * (R : ℤ) ^ 2 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have h1 : (2 * p.1 - 1) ^ 2 % 4 = 1 := by ring_nf; omega
    have h2 : (2 * p.2 - 1) ^ 2 % 4 = 1 := by ring_nf; omega
    omega
  · intro h
    simp only [circle, Set.mem_ofPred_eq] at h
    have hint : 4 * p.1 ^ 2 + (2 * p.2 - 1) ^ 2 = 4 * (R : ℤ) ^ 2 := by
      have : ((4 * p.1 ^ 2 + (2 * p.2 - 1) ^ 2 : ℤ) : ℝ) = ((4 * (R : ℤ) ^ 2 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have h2 : (2 * p.2 - 1) ^ 2 % 4 = 1 := by ring_nf; omega
    omega
  · intro h
    simp only [circle, Set.mem_ofPred_eq] at h
    have hint : (2 * p.1 - 1) ^ 2 + 4 * p.2 ^ 2 = 4 * (R : ℤ) ^ 2 := by
      have : (((2 * p.1 - 1) ^ 2 + 4 * p.2 ^ 2 : ℤ) : ℝ) = ((4 * (R : ℤ) ^ 2 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have h1 : (2 * p.1 - 1) ^ 2 % 4 = 1 := by ring_nf; omega
    omega
  · intro h
    simp only [circle, Set.mem_ofPred_eq] at h
    have hint : (4 * p.1 - 1) ^ 2 + (4 * p.2 - 1) ^ 2 = 16 * (R : ℤ) ^ 2 := by
      have : (((4 * p.1 - 1) ^ 2 + (4 * p.2 - 1) ^ 2 : ℤ) : ℝ) = ((16 * (R : ℤ) ^ 2 : ℤ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    have h1 : (4 * p.1 - 1) ^ 2 % 8 = 1 := by ring_nf; omega
    have h2 : (4 * p.2 - 1) ^ 2 % 8 = 1 := by ring_nf; omega
    omega

theorem special_centres_in_openCellR2 {R : ℕ} (hR : 1 ≤ R) :
    ∀ z ∈ ({((1 / 2 : ℝ), (1 / 2 : ℝ)), (0, 1 / 2), (1 / 2, 0), (1 / 4, 1 / 4)} : Set (ℝ × ℝ)),
      ∃ F : Set (ℝ × ℝ), isOpenCellR2 R F ∧ IsOpen F ∧ z ∈ F := by
  intro z hz
  have hnot : z ∈ (circleUnion R)ᶜ := by
    intro hmem
    obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hmem
    have hsp := special_centres_not_on_circle hR p
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact hsp.1 hp
    · exact hsp.2.1 hp
    · exact hsp.2.2.1 hp
    · exact hsp.2.2.2 hp
  refine ⟨connectedComponentIn (circleUnion R)ᶜ z, ⟨z, hnot, rfl⟩,
    isOpen_openCellR2 ⟨z, hnot, rfl⟩, mem_connectedComponentIn hnot⟩

private lemma convex_openDisk (p : ℤ × ℤ) (R : ℕ) :
    Convex ℝ {w : ℝ × ℝ | ((p.1 : ℝ) - w.1) ^ 2 + ((p.2 : ℝ) - w.2) ^ 2 < (R : ℝ) ^ 2} := by
  intro x hx y hy a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] at hx hy ⊢
  have h1 : (p.1 : ℝ) - (a * x.1 + b * y.1) = a * ((p.1 : ℝ) - x.1) + b * ((p.1 : ℝ) - y.1) := by
    linear_combination -(p.1 : ℝ) * hab
  have h2 : (p.2 : ℝ) - (a * x.2 + b * y.2) = a * ((p.2 : ℝ) - x.2) + b * ((p.2 : ℝ) - y.2) := by
    linear_combination -(p.2 : ℝ) * hab
  rw [h1, h2]
  have hconv1 : (a * ((p.1 : ℝ) - x.1) + b * ((p.1 : ℝ) - y.1)) ^ 2 ≤
      a * ((p.1 : ℝ) - x.1) ^ 2 + b * ((p.1 : ℝ) - y.1) ^ 2 := by
    have : a * ((p.1 : ℝ) - x.1) ^ 2 + b * ((p.1 : ℝ) - y.1) ^ 2 -
        (a * ((p.1 : ℝ) - x.1) + b * ((p.1 : ℝ) - y.1)) ^ 2 =
        a * b * (((p.1 : ℝ) - x.1) - ((p.1 : ℝ) - y.1)) ^ 2 := by
      linear_combination -(a * ((p.1 : ℝ) - x.1) ^ 2 + b * ((p.1 : ℝ) - y.1) ^ 2) * hab
    nlinarith [mul_nonneg ha hb, sq_nonneg (((p.1 : ℝ) - x.1) - ((p.1 : ℝ) - y.1))]
  have hconv2 : (a * ((p.2 : ℝ) - x.2) + b * ((p.2 : ℝ) - y.2)) ^ 2 ≤
      a * ((p.2 : ℝ) - x.2) ^ 2 + b * ((p.2 : ℝ) - y.2) ^ 2 := by
    have : a * ((p.2 : ℝ) - x.2) ^ 2 + b * ((p.2 : ℝ) - y.2) ^ 2 -
        (a * ((p.2 : ℝ) - x.2) + b * ((p.2 : ℝ) - y.2)) ^ 2 =
        a * b * (((p.2 : ℝ) - x.2) - ((p.2 : ℝ) - y.2)) ^ 2 := by
      linear_combination -(a * ((p.2 : ℝ) - x.2) ^ 2 + b * ((p.2 : ℝ) - y.2) ^ 2) * hab
    nlinarith [mul_nonneg ha hb, sq_nonneg (((p.2 : ℝ) - x.2) - ((p.2 : ℝ) - y.2))]
  have hstrict : a * (((p.1 : ℝ) - x.1) ^ 2 + ((p.2 : ℝ) - x.2) ^ 2) +
      b * (((p.1 : ℝ) - y.1) ^ 2 + ((p.2 : ℝ) - y.2) ^ 2) < (R : ℝ) ^ 2 := by
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; linarith
    · nlinarith [mul_lt_mul_of_pos_left hx ha_pos, mul_le_mul_of_nonneg_left hy.le hb]
  linarith

/-- `prop:faces`(b): every open `1`-face `e` of the arrangement in `Ω` has the exact same
lattice-point set (and hence the same matrix `D_R` and rank over every field) as an adjacent
open `2`-cell `F` (`e ⊆ closure F`). -/
theorem openOneFace_same_support_as_adjacent_cell {R : ℕ} (hR : 1 ≤ R)
    {e : Set (ℝ × ℝ)} (he : isOpenOneFace R e) :
    ∃ F : Set (ℝ × ℝ), isOpenCellOmega R F ∧ IsOpen F ∧ e ⊆ closure F ∧
      ∀ z ∈ e, ∀ w ∈ F, support (R : ℝ) z.1 z.2 = support (R : ℝ) w.1 w.2 := by
  classical
  have hRpos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast (show 0 < R by omega)
  rcases he with ⟨p, z₀, hz₀, rfl⟩ | ⟨E, hE, z₀, hz₀, rfl⟩
  · -- Case 1: open circular arc in `(0, 1/2)²`
    set A : Set (ℝ × ℝ) := (circle R p ∩ omegaInt) \ (⋃ q ≠ p, circle R q)
    set e := connectedComponentIn A z₀
    have he_conn : IsConnected e :=
      isConnected_connectedComponentIn_iff.2 hz₀
    have he_sub : e ⊆ A := connectedComponentIn_subset A z₀
    -- For every `z ∈ e`, construct a local inward open convex neighbourhood `U z ⊆ omegaInt \ circleUnion R`
    have hloc : ∀ z ∈ e, ∃ ε > 0,
        Metric.ball z ε ⊆ omegaInt ∧
        (∀ w ∈ Metric.ball z ε, ∀ q ≠ p,
          w ∉ circle R q ∧ (q ∈ support (R : ℝ) w.1 w.2 ↔ q ∈ support (R : ℝ) z.1 z.2)) := by
      intro z hz
      have hzA := he_sub hz
      have hnot : ∀ q ∈ ({p}ᶜ : Set (ℤ × ℤ)), z ∉ circle R q := fun q hq hmem =>
        hzA.2 (Set.mem_iUnion₂.2 ⟨q, hq, hmem⟩)
      obtain ⟨ε₁, hε₁, hstab⟩ := exists_ball_stable R {p}ᶜ z hnot
      obtain ⟨ε₂, hε₂, hsub_int⟩ := Metric.isOpen_iff.1 isOpen_omegaInt z hzA.1.2
      refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂,
        (Metric.ball_subset_ball (min_le_right _ _)).trans hsub_int,
        fun w hw q hq => hstab w (Metric.ball_subset_ball (min_le_left _ _) hw) q hq⟩
    let Dp : Set (ℝ × ℝ) := {w | ((p.1 : ℝ) - w.1) ^ 2 + ((p.2 : ℝ) - w.2) ^ 2 < (R : ℝ) ^ 2}
    let U : ∀ z ∈ e, Set (ℝ × ℝ) := fun z hz => Metric.ball z (hloc z hz).choose ∩ Dp
    have hU_sub : ∀ z (hz : z ∈ e), U z hz ⊆ omegaInt \ circleUnion R := by
      intro z hz w ⟨hwb, hwD⟩
      refine ⟨(hloc z hz).choose_spec.2.1 hwb, fun hmem => ?_⟩
      obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hmem
      by_cases hqp : q = p
      · subst hqp
        simp only [circle, Dp, Set.mem_ofPred_eq] at hq hwD
        linarith
      · exact ((hloc z hz).choose_spec.2.2 w hwb q hqp).1 hq
    have hU_supp : ∀ z (hz : z ∈ e), ∀ w ∈ U z hz,
        support (R : ℝ) w.1 w.2 = support (R : ℝ) z.1 z.2 := by
      intro z hz w ⟨hwb, hwD⟩
      ext q
      by_cases hqp : q = p
      · subst q
        have hzC : z ∈ circle R p := (he_sub hz).1.1
        simp only [circle, Dp, support, Set.mem_ofPred_eq] at hzC hwD ⊢
        exact ⟨fun _ => hzC.le, fun _ => hwD.le⟩
      · exact ((hloc z hz).choose_spec.2.2 w hwb q hqp).2
    have hU_inward : ∀ z (hz : z ∈ e), ∀ r > 0, (Metric.ball z r ∩ Dp).Nonempty := by
      intro z hz r hr
      have hzC : z ∈ circle R p := (he_sub hz).1.1
      simp only [circle, Set.mem_ofPred_eq] at hzC
      let M : ℝ := max |(p.1 : ℝ) - z.1| |(p.2 : ℝ) - z.2| + 1
      have hM : 0 < M := by positivity
      let t : ℝ := min (1 / 2) (r / (2 * M))
      have ht_pos : 0 < t := lt_min (by norm_num) (by positivity)
      have ht_lt1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      have ht_le : t ≤ r / (2 * M) := min_le_right _ _
      let w : ℝ × ℝ := ((1 - t) * z.1 + t * (p.1 : ℝ), (1 - t) * z.2 + t * (p.2 : ℝ))
      refine ⟨w, ?_, ?_⟩
      · simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, w]
        have h1 : (1 - t) * z.1 + t * (p.1 : ℝ) - z.1 = t * ((p.1 : ℝ) - z.1) := by ring
        have h2 : (1 - t) * z.2 + t * (p.2 : ℝ) - z.2 = t * ((p.2 : ℝ) - z.2) := by ring
        rw [h1, h2, abs_mul, abs_mul, abs_of_pos ht_pos]
        have hm1 : |(p.1 : ℝ) - z.1| < M := by linarith [le_max_left |(p.1 : ℝ) - z.1| |(p.2 : ℝ) - z.2|]
        have hm2 : |(p.2 : ℝ) - z.2| < M := by linarith [le_max_right |(p.1 : ℝ) - z.1| |(p.2 : ℝ) - z.2|]
        have htm : t * M ≤ r / 2 := by
          have := mul_le_mul_of_nonneg_right ht_le hM.le
          field_simp [hM.ne'] at this
          linarith
        exact max_lt (by nlinarith) (by nlinarith)
      · simp only [Dp, Set.mem_ofPred_eq, w]
        have h1 : (p.1 : ℝ) - ((1 - t) * z.1 + t * (p.1 : ℝ)) = (1 - t) * ((p.1 : ℝ) - z.1) := by ring
        have h2 : (p.2 : ℝ) - ((1 - t) * z.2 + t * (p.2 : ℝ)) = (1 - t) * ((p.2 : ℝ) - z.2) := by ring
        rw [h1, h2]
        have hid : ((1 - t) * ((p.1 : ℝ) - z.1)) ^ 2 + ((1 - t) * ((p.2 : ℝ) - z.2)) ^ 2 =
            (1 - t) ^ 2 * (((p.1 : ℝ) - z.1) ^ 2 + ((p.2 : ℝ) - z.2) ^ 2) := by ring
        rw [hid, hzC]
        have h1t : (1 - t) ^ 2 < 1 := by nlinarith
        nlinarith [sq_pos_of_pos hRpos]
    have hU_conn : ∀ z (hz : z ∈ e), IsConnected (U z hz) := by
      intro z hz
      refine ⟨hU_inward z hz _ (hloc z hz).choose_spec.1, ?_⟩
      exact ((convex_ball z _).inter (convex_openDisk p R)).isPreconnected
    -- Assign each `z ∈ e` its inward 2-cell `F_z`
    let cellOf : ∀ z ∈ e, Set (ℝ × ℝ) := fun z hz =>
      connectedComponentIn (omegaInt \ circleUnion R) (hU_conn z hz).nonempty.some
    have hU_sub_cell : ∀ z (hz : z ∈ e), U z hz ⊆ cellOf z hz := fun z hz =>
      (hU_conn z hz).isPreconnected.subset_connectedComponentIn
        (hU_conn z hz).nonempty.some_mem (hU_sub z hz)
    -- Show `cellOf` is constant on `e` (open-partition connectedness argument)
    have hz₀_e : z₀ ∈ e := mem_connectedComponentIn hz₀
    set F : Set (ℝ × ℝ) := cellOf z₀ hz₀_e
    have hF_cell : isOpenCellOmega R F :=
      ⟨(hU_conn z₀ hz₀_e).nonempty.some, hU_sub z₀ hz₀_e (hU_conn z₀ hz₀_e).nonempty.some_mem, rfl⟩
    have hcell_eq : ∀ z (hz : z ∈ e), cellOf z hz = F := by
      let O1 : Set (ℝ × ℝ) := ⋃ (z : e) (_ : cellOf z.1 z.2 = F), Metric.ball z.1 (hloc z.1 z.2).choose
      let O2 : Set (ℝ × ℝ) := ⋃ (z : e) (_ : cellOf z.1 z.2 ≠ F), Metric.ball z.1 (hloc z.1 z.2).choose
      have hO1 : IsOpen O1 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
      have hO2 : IsOpen O2 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
      have hcov : e ⊆ O1 ∪ O2 := by
        intro z hz
        by_cases h : cellOf z hz = F
        · exact Or.inl (Set.mem_iUnion₂.2 ⟨⟨z, hz⟩, h, Metric.mem_ball_self (hloc z hz).choose_spec.1⟩)
        · exact Or.inr (Set.mem_iUnion₂.2 ⟨⟨z, hz⟩, h, Metric.mem_ball_self (hloc z hz).choose_spec.1⟩)
      have hdisj : ∀ z (hz : z ∈ e), z ∈ O1 → z ∈ O2 → False := by
        intro z hz h1 h2
        obtain ⟨⟨z1, hz1⟩, heq1, hb1⟩ := Set.mem_iUnion₂.1 h1
        obtain ⟨⟨z2, hz2⟩, hne2, hb2⟩ := Set.mem_iUnion₂.1 h2
        -- Both balls contain `z`, so their intersection contains a small ball `ball z r`
        have hopen12 : IsOpen (Metric.ball z1 (hloc z1 hz1).choose ∩ Metric.ball z2 (hloc z2 hz2).choose) :=
          Metric.isOpen_ball.inter Metric.isOpen_ball
        obtain ⟨r, hr, hsubr⟩ := Metric.isOpen_iff.1 hopen12 z ⟨hb1, hb2⟩
        obtain ⟨w, hwr, hwD⟩ := hU_inward z hz r hr
        have hw1 : w ∈ cellOf z1 hz1 := hU_sub_cell z1 hz1 ⟨(hsubr hwr).1, hwD⟩
        have hw2 : w ∈ cellOf z2 hz2 := hU_sub_cell z2 hz2 ⟨(hsubr hwr).2, hwD⟩
        have hsame : cellOf z1 hz1 = cellOf z2 hz2 := by
          have e1 := connectedComponentIn_eq hw1
          have e2 := connectedComponentIn_eq hw2
          exact e1.trans e2.symm
        exact hne2 (hsame.symm.trans heq1)
      intro z hz
      by_contra hne
      have h1ne : (e ∩ O1).Nonempty :=
        ⟨z₀, hz₀_e, Set.mem_iUnion₂.2 ⟨⟨z₀, hz₀_e⟩, rfl, Metric.mem_ball_self (hloc z₀ hz₀_e).choose_spec.1⟩⟩
      have h2ne : (e ∩ O2).Nonempty :=
        ⟨z, hz, Set.mem_iUnion₂.2 ⟨⟨z, hz⟩, hne, Metric.mem_ball_self (hloc z hz).choose_spec.1⟩⟩
      obtain ⟨x, hx, hx1, hx2⟩ := he_conn.isPreconnected O1 O2 hO1 hO2 hcov h1ne h2ne
      exact hdisj x hx hx1 hx2
    -- Now conclude `e ⊆ closure F` and `support` equality!
    refine ⟨F, hF_cell, isOpen_openCellOmega hF_cell, ?_, ?_⟩
    · intro z hz
      rw [Metric.mem_closure_iff]
      intro r hr
      let r' := min r (hloc z hz).choose
      have hr' : 0 < r' := lt_min hr (hloc z hz).choose_spec.1
      obtain ⟨w, hwb, hwD⟩ := hU_inward z hz r' hr'
      have hwF : w ∈ F := by
        rw [← hcell_eq z hz]
        exact hU_sub_cell z hz ⟨Metric.ball_subset_ball (min_le_right _ _) hwb, hwD⟩
      refine ⟨w, hwF, ?_⟩
      rw [dist_comm]
      exact Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_left _ _) hwb)
    · intro z hz w hw
      have hw0 : (hU_conn z hz).nonempty.some ∈ F := by
        rw [← hcell_eq z hz]
        exact hU_sub_cell z hz (hU_conn z hz).nonempty.some_mem
      have hF_conn : IsConnected F :=
        isConnected_connectedComponentIn_iff.2 (hU_sub z₀ hz₀_e (hU_conn z₀ hz₀_e).nonempty.some_mem)
      have hF_sub : F ⊆ (circleUnion R)ᶜ :=
        fun _ hx => (connectedComponentIn_subset _ _ hx).2
      have h1 := support_const_on_connected hF_conn hF_sub _ hw0 w hw
      have h2 := hU_supp z hz _ (hU_conn z hz).nonempty.some_mem
      exact h2.symm.trans h1
  · -- Case 2: open boundary segment of `∂Ω`
    set A : Set (ℝ × ℝ) := E \ circleUnion R
    set e := connectedComponentIn A z₀
    have he_conn : IsConnected e := isConnected_connectedComponentIn_iff.2 hz₀
    have he_sub : e ⊆ A := connectedComponentIn_subset A z₀
    have hloc : ∀ z ∈ e, ∃ ε > 0,
        ∀ w ∈ Metric.ball z ε, w ∉ circleUnion R ∧
          support (R : ℝ) w.1 w.2 = support (R : ℝ) z.1 z.2 := by
      intro z hz
      have hzA := he_sub hz
      have hnot : ∀ q ∈ (Set.univ : Set (ℤ × ℤ)), z ∉ circle R q := fun q _ hq =>
        hzA.2 (Set.mem_iUnion.2 ⟨q, hq⟩)
      obtain ⟨ε, hε, hstab⟩ := exists_ball_stable R Set.univ z hnot
      refine ⟨ε, hε, fun w hw => ⟨fun hmem => ?_, ?_⟩⟩
      · obtain ⟨q, hq⟩ := Set.mem_iUnion.1 hmem
        exact (hstab w hw q trivial).1 hq
      · ext q
        exact (hstab w hw q trivial).2
    have hU_inward : ∀ z (hz : z ∈ e), ∀ r > 0, (Metric.ball z r ∩ omegaInt).Nonempty := by
      intro z hz r hr
      have hzE : z ∈ E := (he_sub hz).1
      rcases hE with rfl | rfl | rfl | rfl
      · rcases hzE with ⟨hz1, hz2_lo, hz2_hi⟩
        simp only [Set.mem_singleton_iff] at hz1
        let t := min (r / 2) (1 / 4 : ℝ)
        refine ⟨(t, z.2), ?_, ?_⟩
        · simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, hz1, sub_zero, sub_self, abs_zero]
          have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
          rw [abs_of_pos ht0]
          exact max_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hr
        · refine ⟨⟨lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,
                  hz2_lo, hz2_hi⟩
      · rcases hzE with ⟨hz1, hz2_lo, hz2_hi⟩
        simp only [Set.mem_singleton_iff] at hz1
        let t := min (r / 2) (1 / 4 : ℝ)
        refine ⟨(1 / 2 - t, z.2), ?_, ?_⟩
        · simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, hz1, sub_self, abs_zero]
          have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
          have hsub : 1 / 2 - t - 1 / 2 = -t := by ring
          rw [hsub, abs_neg, abs_of_pos ht0]
          exact max_lt (lt_of_le_of_lt (min_le_left _ _) (by linarith)) hr
        · refine ⟨⟨by linarith [min_le_right (r / 2) (1 / 4 : ℝ)],
                   by linarith [lt_min (show (0 : ℝ) < r / 2 by linarith) (by norm_num : (0 : ℝ) < 1 / 4)]⟩,
                  hz2_lo, hz2_hi⟩
      · rcases hzE with ⟨⟨hz1_lo, hz1_hi⟩, hz2⟩
        simp only [Set.mem_singleton_iff] at hz2
        let t := min (r / 2) (1 / 4 : ℝ)
        refine ⟨(z.1, t), ?_, ?_⟩
        · simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, hz2, sub_zero, sub_self, abs_zero]
          have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
          rw [abs_of_pos ht0]
          exact max_lt hr (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        · refine ⟨⟨hz1_lo, hz1_hi⟩,
                  lt_min (by linarith) (by norm_num), lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      · rcases hzE with ⟨⟨hz1_lo, hz1_hi⟩, hz2⟩
        simp only [Set.mem_singleton_iff] at hz2
        let t := min (r / 2) (1 / 4 : ℝ)
        refine ⟨(z.1, 1 / 2 - t), ?_, ?_⟩
        · simp only [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, hz2, sub_self, abs_zero]
          have ht0 : 0 < t := lt_min (by linarith) (by norm_num)
          have hsub : 1 / 2 - t - 1 / 2 = -t := by ring
          rw [hsub, abs_neg, abs_of_pos ht0]
          exact max_lt hr (lt_of_le_of_lt (min_le_left _ _) (by linarith))
        · refine ⟨⟨hz1_lo, hz1_hi⟩,
                  by linarith [min_le_right (r / 2) (1 / 4 : ℝ)],
                  by linarith [lt_min (show (0 : ℝ) < r / 2 by linarith) (by norm_num : (0 : ℝ) < 1 / 4)]⟩
    let U : ∀ z ∈ e, Set (ℝ × ℝ) := fun z hz => Metric.ball z (hloc z hz).choose ∩ omegaInt
    have hU_sub : ∀ z (hz : z ∈ e), U z hz ⊆ omegaInt \ circleUnion R := fun z hz w ⟨hwb, hwi⟩ =>
      ⟨hwi, ((hloc z hz).choose_spec.2 w hwb).1⟩
    have hU_conn : ∀ z (hz : z ∈ e), IsConnected (U z hz) := by
      intro z hz
      refine ⟨hU_inward z hz _ (hloc z hz).choose_spec.1, ?_⟩
      exact ((convex_ball z _).inter ((convex_Ioo (0 : ℝ) (1 / 2)).prod (convex_Ioo (0 : ℝ) (1 / 2)))).isPreconnected
    let cellOf : ∀ z ∈ e, Set (ℝ × ℝ) := fun z hz =>
      connectedComponentIn (omegaInt \ circleUnion R) (hU_conn z hz).nonempty.some
    have hU_sub_cell : ∀ z (hz : z ∈ e), U z hz ⊆ cellOf z hz := fun z hz =>
      (hU_conn z hz).isPreconnected.subset_connectedComponentIn
        (hU_conn z hz).nonempty.some_mem (hU_sub z hz)
    have hz₀_e : z₀ ∈ e := mem_connectedComponentIn hz₀
    set F : Set (ℝ × ℝ) := cellOf z₀ hz₀_e
    have hF_cell : isOpenCellOmega R F :=
      ⟨(hU_conn z₀ hz₀_e).nonempty.some, hU_sub z₀ hz₀_e (hU_conn z₀ hz₀_e).nonempty.some_mem, rfl⟩
    have hcell_eq : ∀ z (hz : z ∈ e), cellOf z hz = F := by
      let O1 : Set (ℝ × ℝ) := ⋃ (z : e) (_ : cellOf z.1 z.2 = F), Metric.ball z.1 (hloc z.1 z.2).choose
      let O2 : Set (ℝ × ℝ) := ⋃ (z : e) (_ : cellOf z.1 z.2 ≠ F), Metric.ball z.1 (hloc z.1 z.2).choose
      have hO1 : IsOpen O1 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
      have hO2 : IsOpen O2 := isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
      have hcov : e ⊆ O1 ∪ O2 := by
        intro z hz
        by_cases h : cellOf z hz = F
        · exact Or.inl (Set.mem_iUnion₂.2 ⟨⟨z, hz⟩, h, Metric.mem_ball_self (hloc z hz).choose_spec.1⟩)
        · exact Or.inr (Set.mem_iUnion₂.2 ⟨⟨z, hz⟩, h, Metric.mem_ball_self (hloc z hz).choose_spec.1⟩)
      have hdisj : ∀ z (hz : z ∈ e), z ∈ O1 → z ∈ O2 → False := by
        intro z hz h1 h2
        obtain ⟨⟨z1, hz1⟩, heq1, hb1⟩ := Set.mem_iUnion₂.1 h1
        obtain ⟨⟨z2, hz2⟩, hne2, hb2⟩ := Set.mem_iUnion₂.1 h2
        have hopen12 : IsOpen (Metric.ball z1 (hloc z1 hz1).choose ∩ Metric.ball z2 (hloc z2 hz2).choose) :=
          Metric.isOpen_ball.inter Metric.isOpen_ball
        obtain ⟨r, hr, hsubr⟩ := Metric.isOpen_iff.1 hopen12 z ⟨hb1, hb2⟩
        obtain ⟨w, hwr, hwi⟩ := hU_inward z hz r hr
        have hw1 : w ∈ cellOf z1 hz1 := hU_sub_cell z1 hz1 ⟨(hsubr hwr).1, hwi⟩
        have hw2 : w ∈ cellOf z2 hz2 := hU_sub_cell z2 hz2 ⟨(hsubr hwr).2, hwi⟩
        have hsame : cellOf z1 hz1 = cellOf z2 hz2 :=
          (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq hw2).symm
        exact hne2 (hsame.symm.trans heq1)
      intro z hz
      by_contra hne
      have h1ne : (e ∩ O1).Nonempty :=
        ⟨z₀, hz₀_e, Set.mem_iUnion₂.2 ⟨⟨z₀, hz₀_e⟩, rfl, Metric.mem_ball_self (hloc z₀ hz₀_e).choose_spec.1⟩⟩
      have h2ne : (e ∩ O2).Nonempty :=
        ⟨z, hz, Set.mem_iUnion₂.2 ⟨⟨z, hz⟩, hne, Metric.mem_ball_self (hloc z hz).choose_spec.1⟩⟩
      obtain ⟨x, hx, hx1, hx2⟩ := he_conn.isPreconnected O1 O2 hO1 hO2 hcov h1ne h2ne
      exact hdisj x hx hx1 hx2
    refine ⟨F, hF_cell, isOpen_openCellOmega hF_cell, ?_, ?_⟩
    · intro z hz
      rw [Metric.mem_closure_iff]
      intro r hr
      let r' := min r (hloc z hz).choose
      have hr' : 0 < r' := lt_min hr (hloc z hz).choose_spec.1
      obtain ⟨w, hwb, hwi⟩ := hU_inward z hz r' hr'
      have hwF : w ∈ F := by
        rw [← hcell_eq z hz]
        exact hU_sub_cell z hz ⟨Metric.ball_subset_ball (min_le_right _ _) hwb, hwi⟩
      refine ⟨w, hwF, ?_⟩
      rw [dist_comm]
      exact Metric.mem_ball.1 (Metric.ball_subset_ball (min_le_left _ _) hwb)
    · intro z hz w hw
      have hw0 : (hU_conn z hz).nonempty.some ∈ F := by
        rw [← hcell_eq z hz]
        exact hU_sub_cell z hz (hU_conn z hz).nonempty.some_mem
      have hF_conn : IsConnected F :=
        isConnected_connectedComponentIn_iff.2 (hU_sub z₀ hz₀_e (hU_conn z₀ hz₀_e).nonempty.some_mem)
      have hF_sub : F ⊆ (circleUnion R)ᶜ :=
        fun _ hx => (connectedComponentIn_subset _ _ hx).2
      have h1 := support_const_on_connected hF_conn hF_sub _ hw0 w hw
      have h2 := ((hloc z hz).choose_spec.2 _ (hU_conn z hz).nonempty.some_mem.1).2
      exact h2.symm.trans h1

/-- Corollary of `prop:faces`(b): the matrix `D_R` and its rank over every field are equal
on `e` and on the adjacent open `2`-cell `F`. -/
theorem openOneFace_same_disk_and_rank {R : ℕ} (hR : 1 ≤ R)
    {e : Set (ℝ × ℝ)} (he : isOpenOneFace R e) :
    ∃ F : Set (ℝ × ℝ), isOpenCellOmega R F ∧ IsOpen F ∧ e ⊆ closure F ∧
      ∀ (K : Type*) [Field K], ∀ z ∈ e, ∀ w ∈ F,
        disk K (R : ℝ) z.1 z.2 = disk K (R : ℝ) w.1 w.2 ∧
        (disk K (R : ℝ) z.1 z.2).eRank = (disk K (R : ℝ) w.1 w.2).eRank := by
  obtain ⟨F, hF, hFopen, hclos, hsupp⟩ := openOneFace_same_support_as_adjacent_cell hR he
  refine ⟨F, hF, hFopen, hclos, fun K _ z hz w hw => ?_⟩
  have hmat : disk K (R : ℝ) z.1 z.2 = disk K (R : ℝ) w.1 w.2 := by
    ext i j
    simp only [disk]
    rw [hsupp z hz w hw]
  exact ⟨hmat, by rw [hmat]⟩

/-- Helper for `prop:faces`(c): any boundary point `(a, b) ∈ ∂Ω \ {(0, 0)}` has at most `R` corners. -/
private lemma ncard_corners_le_R_of_boundary_ne_zero {R : ℕ} (_hR : 1 ≤ R) {a b : ℝ}
    (hab : (a, b) ∈ omegaBoundary) (hne : (a, b) ≠ (0, 0)) :
    (corners (R : ℝ) a b).ncard ≤ R := by
  have hhalf : ∀ b' : ℝ, (corners (R : ℝ) (1 / 2) b').ncard ≤ R := by
    intro b'
    have hinj : Set.InjOn Prod.fst (corners (R : ℝ) (1 / 2) b') :=
      fun p hp q hq heq => corner_ext_of_fst hp hq heq
    have himg : Prod.fst '' corners (R : ℝ) (1 / 2) b' ⊆
        (fun k : ℕ => (k : ℝ) + 1 / 2) '' ((Finset.range R : Finset ℕ) : Set ℕ) := by
      rintro x ⟨p, hp, rfl⟩
      have hx : p.1 ∈ folded (1 / 2 : ℝ) := hp.prop.1
      rw [folded_half] at hx
      obtain ⟨k, hk⟩ := hx
      have hk_lt : k < R := by
        by_contra! hge
        have hge' : (R : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        have hsq := hp.prop.2.2
        rw [← hk] at hsq
        nlinarith [sq_nonneg p.2, Nat.cast_nonneg (α := ℝ) R]
      exact ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 hk_lt), hk⟩
    calc (corners (R : ℝ) (1 / 2) b').ncard
        = (Prod.fst '' corners (R : ℝ) (1 / 2) b').ncard := hinj.ncard_image.symm
      _ ≤ ((fun k : ℕ => (k : ℝ) + 1 / 2) '' ((Finset.range R : Finset ℕ) : Set ℕ)).ncard :=
            Set.ncard_le_ncard himg ((Finset.finite_toSet _).image _)
      _ ≤ ((Finset.range R : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_image_le (Finset.finite_toSet _)
      _ = R := by rw [Set.ncard_coe_finset, Finset.card_range]
  have hzero_pos : ∀ b' : ℝ, 0 < b' → b' ≤ 1 / 2 → (corners (R : ℝ) 0 b').ncard ≤ R := by
    intro b' hb'0 hb'1
    have hinj : Set.InjOn Prod.fst (corners (R : ℝ) 0 b') :=
      fun p hp q hq heq => corner_ext_of_fst hp hq heq
    have himg : Prod.fst '' corners (R : ℝ) 0 b' ⊆
        (fun k : ℕ => (k : ℝ)) '' ((Finset.range R : Finset ℕ) : Set ℕ) := by
      rintro x ⟨p, hp, rfl⟩
      have hx : p.1 ∈ folded (0 : ℝ) := hp.prop.1
      rw [folded_zero] at hx
      obtain ⟨k, hk⟩ := hx
      simp only [add_zero] at hk
      -- Every `y ∈ folded b'` satisfies `y ≥ b' > 0`
      have hy_ge : b' ≤ p.2 := by
        obtain ⟨j, hj⟩ := hp.prop.2.1
        rw [← hj]
        by_cases hj0 : j = 0
        · subst hj0; simp [abs_of_pos hb'0]
        · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
          have htri : |(j : ℝ)| - |b'| ≤ |(j : ℝ) - b'| := abs_sub_abs_le_abs_sub _ _
          rw [abs_of_pos hb'0] at htri
          linarith
      have hk_lt : k < R := by
        by_contra! hge
        have hge' : (R : ℝ) ≤ (k : ℝ) := by exact_mod_cast hge
        have hsq := hp.prop.2.2
        rw [← hk] at hsq
        nlinarith [Nat.cast_nonneg (α := ℝ) R]
      exact ⟨k, Finset.mem_coe.2 (Finset.mem_range.2 hk_lt), hk⟩
    calc (corners (R : ℝ) 0 b').ncard
        = (Prod.fst '' corners (R : ℝ) 0 b').ncard := hinj.ncard_image.symm
      _ ≤ ((fun k : ℕ => (k : ℝ)) '' ((Finset.range R : Finset ℕ) : Set ℕ)).ncard :=
            Set.ncard_le_ncard himg ((Finset.finite_toSet _).image _)
      _ ≤ ((Finset.range R : Finset ℕ) : Set ℕ).ncard :=
            Set.ncard_image_le (Finset.finite_toSet _)
      _ = R := by rw [Set.ncard_coe_finset, Finset.card_range]
  rcases hab with ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hnotint⟩
  simp only [omegaInt, Set.mem_prod, Set.mem_Ioo, not_and_or, not_lt] at hnotint
  rcases hnotint with (ha_le0 | ha_ge) | (hb_le0 | hb_ge)
  · have ha_eq : a = 0 := le_antisymm ha_le0 ha0
    subst ha_eq
    have hb_pos : 0 < b := lt_of_le_of_ne hb0 fun h => hne (Prod.ext rfl h.symm)
    exact hzero_pos b hb_pos hb1
  · have ha_eq : a = 1 / 2 := le_antisymm ha1 ha_ge
    subst ha_eq
    exact hhalf b
  · have hb_eq : b = 0 := le_antisymm hb_le0 hb0
    subst hb_eq
    have ha_pos : 0 < a := lt_of_le_of_ne ha0 fun h => hne (Prod.ext h.symm rfl)
    rw [← ncard_corners_swap]
    exact hzero_pos a ha_pos ha1
  · have hb_eq : b = 1 / 2 := le_antisymm hb1 hb_ge
    subst hb_eq
    rw [← ncard_corners_swap]
    exact hhalf a

/-- `prop:faces`(c), `R ≥ 3`: no centre `(a, b) ∈ ∂Ω` attains the maximum rank `4R - ⌊√8 R⌋`. -/
theorem boundary_rank_lt_max_of_ge_three (F : Type*) [Field F] {R : ℕ} (hR : 3 ≤ R) {a b : ℝ}
    (hab : (a, b) ∈ omegaBoundary) :
    (disk F (R : ℝ) a b).eRank < ((4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℕ) : ℕ∞) := by
  have hR1 : 1 ≤ R := by omega
  have hm_lt := floor_sqrt_eight_mul_lt_three_mul hR1
  by_cases h0 : (a, b) = (0, 0)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    rw [eRank_disk_origin F hR1, floor_sqrt_two_mul_eq]
    have hlt : 2 * R + 1 - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ / 2 < 4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ := by
      omega
    exact_mod_cast hlt
  · rw [eRank_disk]
    have hle := ncard_corners_le_R_of_boundary_ne_zero hR1 hab h0
    have hlt : (corners (R : ℝ) a b).ncard < 4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ := by omega
    exact_mod_cast hlt

/-- `prop:faces`(c), `R ∈ {1, 2}`: the unique point on `∂Ω` attaining the maximum rank
`4R - ⌊√8 R⌋` is `(0, 0)`. -/
theorem boundary_attains_max_iff_origin_of_le_two (F : Type*) [Field F] {R : ℕ}
    (hR : R = 1 ∨ R = 2) {a b : ℝ} (hab : (a, b) ∈ omegaBoundary) :
    (disk F (R : ℝ) a b).eRank = ((4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ : ℕ) : ℕ∞) ↔
      (a, b) = (0, 0) := by
  have hR1 : 1 ≤ R := by omega
  have hm_lt := floor_sqrt_eight_mul_lt_three_mul hR1
  constructor
  · intro heq
    by_contra hne
    rw [eRank_disk] at heq
    have hnat : (corners (R : ℝ) a b).ncard = 4 * R - ⌊Real.sqrt 8 * (R : ℝ)⌋₊ := by
      exact_mod_cast heq
    have hle := ncard_corners_le_R_of_boundary_ne_zero hR1 hab hne
    omega
  · intro h0
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
    rw [eRank_disk_origin F hR1, floor_sqrt_two_mul_eq]
    rcases hR with rfl | rfl
    · have hm : ⌊Real.sqrt 8 * (1 : ℝ)⌋₊ = 2 := by
        have hlo : (2 : ℝ) ≤ Real.sqrt 8 * (1 : ℝ) := by
          rw [mul_one, show (2 : ℝ) = Real.sqrt 4 by norm_num]
          exact Real.sqrt_le_sqrt (by norm_num)
        have hhi : Real.sqrt 8 * (1 : ℝ) < 3 := by
          rw [mul_one, show (3 : ℝ) = Real.sqrt 9 by norm_num]
          exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
        exact le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 (by push_cast; exact hhi)))
          (Nat.le_floor (by push_cast; exact hlo))
      rw [Nat.cast_one, hm]
    · have hm : ⌊Real.sqrt 8 * (2 : ℝ)⌋₊ = 5 := by
        have hlo : (5 : ℝ) ≤ Real.sqrt 8 * (2 : ℝ) := by
          have hsq : (5 : ℝ) ^ 2 ≤ (Real.sqrt 8 * (2 : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 8]
        have hhi : Real.sqrt 8 * (2 : ℝ) < 6 := by
          have hsq : (Real.sqrt 8 * (2 : ℝ)) ^ 2 < (6 : ℝ) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
          nlinarith [Real.sqrt_nonneg 8]
        exact le_antisymm (Nat.lt_succ_iff.1 ((Nat.floor_lt (by positivity)).2 (by push_cast; exact hhi)))
          (Nat.le_floor (by push_cast; exact hlo))
      rw [Nat.cast_ofNat, hm]

end PropFaces

end LatticeDisk
