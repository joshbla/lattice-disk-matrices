import LatticeDisk.Basic

/-!
# Term rank

The term rank of a zero pattern, the easy half of König's theorem, and the symmetries of the
centre for term rank (Section 1).
-/

namespace LatticeDisk

variable {α β γ δ ι : Type*}

/-- A set of positions in distinct rows and distinct columns. -/
def IsMatching (M : Set (α × β)) : Prop :=
  M.InjOn Prod.fst ∧ M.InjOn Prod.snd

/-- The term rank of a zero pattern `S`: the maximum size of a matching inside `S`.
It is meaningful for finite patterns; see `exists_matching_card_eq`. -/
noncomputable def termRank (S : Set (α × β)) : ℕ :=
  sSup {n | ∃ M : Finset (α × β), (M : Set (α × β)) ⊆ S ∧ IsMatching (M : Set (α × β)) ∧
    M.card = n}

/-- The nonempty rows of a pattern. -/
def rows (S : Set (α × β)) : Set α := Prod.fst '' S

/-- The nonempty columns of a pattern. -/
def cols (S : Set (α × β)) : Set β := Prod.snd '' S

lemma mem_rows {S : Set (α × β)} {i : α} : i ∈ rows S ↔ ∃ j, (i, j) ∈ S := by
  simp [rows]

lemma mem_cols {S : Set (α × β)} {j : β} : j ∈ cols S ↔ ∃ i, (i, j) ∈ S := by
  simp [cols]

lemma termRank_le {S : Set (α × β)} {n : ℕ}
    (h : ∀ M : Finset (α × β), (M : Set (α × β)) ⊆ S → IsMatching (M : Set (α × β)) →
      M.card ≤ n) : termRank S ≤ n := by
  refine csSup_le (by exact ⟨0, ∅, by simp, by simp [IsMatching], by simp⟩) ?_
  rintro _ ⟨M, h1, h2, rfl⟩
  exact h M h1 h2

lemma bddAbove_matchings {S : Set (α × β)} (hS : S.Finite) :
    BddAbove {n | ∃ M : Finset (α × β), (M : Set (α × β)) ⊆ S ∧
      IsMatching (M : Set (α × β)) ∧ M.card = n} := by
  refine ⟨hS.toFinset.card, ?_⟩
  rintro _ ⟨M, h1, -, rfl⟩
  exact Finset.card_le_card fun x hx => hS.mem_toFinset.2 (h1 hx)

lemma card_le_termRank {S : Set (α × β)} (hS : S.Finite) {M : Finset (α × β)}
    (h1 : (M : Set (α × β)) ⊆ S) (h2 : IsMatching (M : Set (α × β))) : M.card ≤ termRank S :=
  le_csSup (bddAbove_matchings hS) ⟨M, h1, h2, rfl⟩

/-- The maximum in the definition of the term rank is attained. -/
lemma exists_matching_card_eq {S : Set (α × β)} (hS : S.Finite) :
    ∃ M : Finset (α × β), (M : Set (α × β)) ⊆ S ∧ IsMatching (M : Set (α × β)) ∧
      M.card = termRank S :=
  Nat.sSup_mem (by exact ⟨0, ∅, by simp, by simp [IsMatching], by simp⟩) (bddAbove_matchings hS)

lemma le_termRank_of_injOn {S : Set (α × β)} (hS : S.Finite) (s : Finset ι) (f : ι → α)
    (g : ι → β) (hf : Set.InjOn f s) (hg : Set.InjOn g s) (h : ∀ i ∈ s, (f i, g i) ∈ S) :
    s.card ≤ termRank S := by
  classical
  have hc : (s.image fun i => (f i, g i)).card = s.card :=
    Finset.card_image_of_injOn fun x hx y hy hxy => hf hx hy (congrArg Prod.fst hxy)
  rw [← hc]
  refine card_le_termRank hS ?_ ⟨?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    exact h i hi
  · intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    rw [hf hi hj hpq]
  · intro p hp q hq hpq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hp)
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hq)
    rw [hg hi hj hpq]

/-- The easy half of König's theorem: a cover by lines bounds every matching. -/
lemma termRank_le_of_cover {S : Set (α × β)} (I : Finset α) (J : Finset β)
    (h : ∀ i j, (i, j) ∈ S → i ∈ I ∨ j ∈ J) : termRank S ≤ I.card + J.card := by
  classical
  refine termRank_le fun M hM hmat => ?_
  have h1 : (M.filter fun p => p.1 ∈ I).card ≤ I.card :=
    Finset.card_le_card_of_injOn Prod.fst (fun p hp => (Finset.mem_filter.1 hp).2)
      (hmat.1.mono fun p hp => (Finset.mem_filter.1 hp).1)
  have h2 : (M.filter fun p => ¬ p.1 ∈ I).card ≤ J.card :=
    Finset.card_le_card_of_injOn Prod.snd
      (fun p hp => (h p.1 p.2 (hM (Finset.mem_filter.1 hp).1)).resolve_left
        (Finset.mem_filter.1 hp).2)
      (hmat.2.mono fun p hp => (Finset.mem_filter.1 hp).1)
  have := Finset.card_filter_add_card_filter_not (s := M) (fun p => p.1 ∈ I)
  omega

lemma termRank_mono {S T : Set (α × β)} (hT : T.Finite) (h : S ⊆ T) :
    termRank S ≤ termRank T :=
  termRank_le fun _ h1 h2 => card_le_termRank hT (h1.trans h) h2

lemma termRank_le_rows {S : Set (α × β)} (hS : S.Finite) : termRank S ≤ (rows S).ncard := by
  have hf : (rows S).Finite := hS.image _
  have := termRank_le_of_cover (S := S) hf.toFinset ∅ fun i j h =>
    Or.inl (hf.mem_toFinset.2 ⟨_, h, rfl⟩)
  rwa [Finset.card_empty, add_zero, ← Set.ncard_eq_toFinset_card _ hf] at this

lemma termRank_le_cols {S : Set (α × β)} (hS : S.Finite) : termRank S ≤ (cols S).ncard := by
  have hf : (cols S).Finite := hS.image _
  have := termRank_le_of_cover (S := S) ∅ hf.toFinset fun i j h =>
    Or.inr (hf.mem_toFinset.2 ⟨_, h, rfl⟩)
  rwa [Finset.card_empty, zero_add, ← Set.ncard_eq_toFinset_card _ hf] at this

/-- Relabelling lines injectively (and adding empty lines) does not change the term rank. -/
lemma termRank_image {S : Set (α × β)} (hS : S.Finite) {f : α → γ} {g : β → δ}
    (hf : Function.Injective f) (hg : Function.Injective g) :
    termRank (Prod.map f g '' S) = termRank S := by
  classical
  apply le_antisymm
  · refine termRank_le fun M hM hmat => ?_
    obtain ⟨N, hN, rfl⟩ := Finset.subset_set_image_iff.1 hM
    refine Finset.card_image_le.trans (card_le_termRank hS hN ⟨?_, ?_⟩)
    · intro p hp q hq h
      exact (hf.prodMap hg) (hmat.1 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hq)) (congrArg f h))
    · intro p hp q hq h
      exact (hf.prodMap hg) (hmat.2 (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hp))
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ hq)) (congrArg g h))
  · refine termRank_le fun M hM hmat => ?_
    refine le_termRank_of_injOn (hS.image _) M (fun p => f p.1) (fun p => g p.2)
      (fun p hp q hq h => hmat.1 hp hq (hf h)) (fun p hp q hq h => hmat.2 hp hq (hg h))
      fun p hp => ⟨p, hM hp, rfl⟩

lemma termRank_swap {S : Set (α × β)} (hS : S.Finite) :
    termRank (Prod.swap '' S) = termRank S := by
  have key : ∀ {α β : Type _} {S : Set (α × β)}, S.Finite →
      termRank S ≤ termRank (Prod.swap '' S) := fun {α β S} hS =>
    termRank_le fun M hM hmat => le_termRank_of_injOn (hS.image _) M Prod.snd Prod.fst
      hmat.2 hmat.1 fun p hp => ⟨p, hM hp, rfl⟩
  apply le_antisymm _ (key hS)
  refine termRank_le fun M hM hmat => le_termRank_of_injOn hS M Prod.snd Prod.fst
      hmat.2 hmat.1 fun p hp => ?_
  obtain ⟨q, hq, h⟩ := hM hp
  rw [← h]; exact hq

/-! ### Patterns depending only on the distance to the centre -/

/-- The lattice points whose squared distance to `(a, b)` lies in `Q`. -/
def shell (Q : Set ℝ) (a b : ℝ) : Set (ℤ × ℤ) :=
  {p | ((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2 ∈ Q}

lemma support_eq_shell (ρ a b : ℝ) : support ρ a b = shell (Set.Iic (ρ ^ 2)) a b := rfl

/-- The lattice annulus `A_{R,r}(a, b)`: open inner boundary, closed outer boundary. -/
def annulus (R r a b : ℝ) : Set (ℤ × ℤ) :=
  {p | r ^ 2 < ((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2 ∧
    ((p.1 : ℝ) - a) ^ 2 + ((p.2 : ℝ) - b) ^ 2 ≤ R ^ 2}

lemma annulus_eq_shell (R r a b : ℝ) : annulus R r a b = shell (Set.Ioc (r ^ 2) (R ^ 2)) a b := rfl

lemma annulus_subset_support (R r a b : ℝ) : annulus R r a b ⊆ support R a b := fun _ h => h.2

lemma finite_support (ρ a b : ℝ) : (support ρ a b).Finite := by
  refine ((Set.finite_Icc ⌈a - |ρ|⌉ ⌊a + |ρ|⌋).prod
    (Set.finite_Icc ⌈b - |ρ|⌉ ⌊b + |ρ|⌋)).subset ?_
  rintro ⟨i, j⟩ h
  simp only [support, Set.mem_ofPred_eq] at h
  have h1 := abs_le.1 (abs_le_of_sq_le_sq' (a := (i : ℝ) - a) (b := |ρ|)
    (by rw [sq_abs]; nlinarith [sq_nonneg ((j : ℝ) - b)]) (abs_nonneg _) |> abs_le.2)
  have h2 := abs_le.1 (abs_le_of_sq_le_sq' (a := (j : ℝ) - b) (b := |ρ|)
    (by rw [sq_abs]; nlinarith [sq_nonneg ((i : ℝ) - a)]) (abs_nonneg _) |> abs_le.2)
  exact ⟨⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩,
    ⟨Int.ceil_le.2 (by linarith), Int.le_floor.2 (by linarith)⟩⟩

lemma finite_annulus (R r a b : ℝ) : (annulus R r a b).Finite :=
  (finite_support R a b).subset (annulus_subset_support R r a b)

lemma shell_translate (Q : Set ℝ) (a b : ℝ) (m n : ℤ) :
    shell Q (a + m) (b + n) = Prod.map (· + m) (· + n) '' shell Q a b := by
  ext ⟨i, j⟩
  constructor
  · intro h
    refine ⟨(i - m, j - n), ?_, by simp⟩
    simp only [shell, Set.mem_ofPred_eq] at h ⊢
    push_cast
    convert h using 1; ring
  · rintro ⟨⟨i', j'⟩, h, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    simp only [shell, Set.mem_ofPred_eq] at h ⊢
    push_cast
    convert h using 1; ring

lemma shell_neg_left (Q : Set ℝ) (a b : ℝ) :
    shell Q (-a) b = Prod.map Neg.neg id '' shell Q a b := by
  ext ⟨i, j⟩
  constructor
  · intro h
    refine ⟨(-i, j), ?_, by simp⟩
    simp only [shell, Set.mem_ofPred_eq] at h ⊢
    push_cast
    convert h using 1; ring
  · rintro ⟨⟨i', j'⟩, h, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    simp only [shell, Set.mem_ofPred_eq] at h ⊢
    push_cast
    convert h using 1; simp only [id]; ring

lemma shell_swap (Q : Set ℝ) (a b : ℝ) : shell Q b a = Prod.swap '' shell Q a b := by
  ext ⟨i, j⟩
  constructor
  · intro h
    refine ⟨(j, i), ?_, rfl⟩
    simpa only [shell, Set.mem_ofPred_eq, add_comm] using h
  · rintro ⟨⟨i', j'⟩, h, h'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h'
    simpa only [shell, Set.mem_ofPred_eq, add_comm] using h

/-- Section 1: integer translations of the centre preserve term rank (disks, annuli and every
other finite pattern that depends only on the distance to the centre). -/
theorem termRank_shell_translate {Q : Set ℝ} {a b : ℝ} (h : (shell Q a b).Finite) (m n : ℤ) :
    termRank (shell Q (a + m) (b + n)) = termRank (shell Q a b) := by
  rw [shell_translate, termRank_image h (add_left_injective m) (add_left_injective n)]

theorem termRank_shell_swap {Q : Set ℝ} {a b : ℝ} (h : (shell Q a b).Finite) :
    termRank (shell Q b a) = termRank (shell Q a b) := by
  rw [shell_swap, termRank_swap h]

/-- Section 1: reflecting a coordinate of the centre across `m / 2` (that is, across a point of
`ℤ` or `ℤ + 1/2`) preserves term rank. -/
theorem termRank_shell_reflect_left {Q : Set ℝ} {a b : ℝ} (h : (shell Q a b).Finite) (m : ℤ) :
    termRank (shell Q (m - a) b) = termRank (shell Q a b) := by
  have h' : (shell Q (-a) b).Finite := by rw [shell_neg_left]; exact h.image _
  have := termRank_shell_translate h' m 0
  rw [show (m : ℝ) - a = -a + m by ring, show b = b + (0 : ℤ) by simp, this, shell_neg_left,
    termRank_image h neg_injective Function.injective_id]
  simp

theorem termRank_shell_reflect_right {Q : Set ℝ} {a b : ℝ} (h : (shell Q a b).Finite) (m : ℤ) :
    termRank (shell Q a (m - b)) = termRank (shell Q a b) := by
  have h' : (shell Q b a).Finite := by rw [shell_swap]; exact h.image _
  have h'' : (shell Q (m - b) a).Finite := by
    rw [show (m : ℝ) - b = -b + m by ring, show a = a + (0 : ℤ) by simp, shell_translate,
      shell_neg_left]
    exact (h'.image _).image _
  rw [termRank_shell_swap h'', termRank_shell_reflect_left h', termRank_shell_swap h]

/-- Section 1 for term rank: the disk at any centre has the term rank of one in `[0, 1/2]²`,
which by transposition can be taken with `a' ≤ b'`. One reduced centre serves all patterns that
depend only on the distance to the centre. -/
theorem exists_reduced_centre_termRank (a b : ℝ) :
    ∃ a' b' : ℝ, 0 ≤ a' ∧ a' ≤ b' ∧ b' ≤ 1 / 2 ∧
      ∀ Q : Set ℝ, (∀ x y, (shell Q x y).Finite) →
        termRank (shell Q a' b') = termRank (shell Q a b) := by
  have key : ∀ a : ℝ, ∃ a', 0 ≤ a' ∧ a' ≤ 1 / 2 ∧
      ∀ Q : Set ℝ, (∀ x y, (shell Q x y).Finite) → ∀ b,
        termRank (shell Q a' b) = termRank (shell Q a b) := by
    intro a
    have h0 := Int.fract_nonneg a
    have h1 := Int.fract_lt_one a
    have h : ∀ Q : Set ℝ, (∀ x y, (shell Q x y).Finite) → ∀ b,
        termRank (shell Q (Int.fract a) b) = termRank (shell Q a b) := by
      intro Q hQ b
      have := termRank_shell_translate (hQ (Int.fract a) b) ⌊a⌋ 0
      rw [Int.fract_add_floor] at this
      simpa using this.symm
    rcases le_total (Int.fract a) (1 / 2) with h2 | h2
    · exact ⟨_, h0, h2, h⟩
    · refine ⟨(1 : ℤ) - Int.fract a, by push_cast; linarith, by push_cast; linarith, ?_⟩
      intro Q hQ b
      rw [termRank_shell_reflect_left (hQ _ _), h Q hQ]
  obtain ⟨a', h1, h2, h3⟩ := key a
  obtain ⟨b', h4, h5, h6⟩ := key b
  have h7 : ∀ Q : Set ℝ, (∀ x y, (shell Q x y).Finite) →
      termRank (shell Q a' b') = termRank (shell Q a b) := by
    intro Q hQ
    rw [h3 Q hQ, termRank_shell_swap (hQ _ _), h6 Q hQ, termRank_shell_swap (hQ _ _)]
  rcases le_total a' b' with h | h
  · exact ⟨a', b', h1, h, h5, h7⟩
  · exact ⟨b', a', h4, h, h2, fun Q hQ => by rw [termRank_shell_swap (hQ _ _), h7 Q hQ]⟩

end LatticeDisk
