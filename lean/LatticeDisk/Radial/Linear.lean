import LatticeDisk.Radial.Uniform

/-!
# Exact theory of linear polynomials (`thm:radial-nongeneric`(b))

The determinant identity for Hessenberg-shaped truncations of `α₀ + α₁ (u_i + v_j)`, the block
decomposition of Schoenberg--Whitney shapes for `d = 2`, and the resulting exact rank. All indices
start at `0`.
-/

namespace LatticeDisk.Radial

open Finset Ferrers Polynomial

section Det

variable {S : Type*} [CommRing S]

/-- The determinant of the leading `n × n` block of an infinite array. -/
def detN (n : ℕ) (A : ℕ → ℕ → S) : S := (Matrix.of fun i j : Fin n => A i j).det

lemma detN_congr {n : ℕ} {A A' : ℕ → ℕ → S} (h : ∀ i < n, ∀ j < n, A i j = A' i j) :
    detN n A = detN n A' := by
  unfold detN
  congr 1
  ext i j
  exact h i i.2 j j.2

/-- Expansion along a last column supported in the top row. -/
lemma detN_top {n : ℕ} {A : ℕ → ℕ → S} (h : ∀ i, 1 ≤ i → i < n + 1 → A i n = 0) :
    detN (n + 1) A = (-1) ^ n * A 0 n * detN n fun i j => A (i + 1) j := by
  unfold detN
  rw [Matrix.det_succ_column _ (Fin.last n), sum_eq_single 0]
  · congr 2
    · simp
    · ext i j; simp
  · intro i _ hi
    have h1 : 1 ≤ (i : ℕ) := Nat.one_le_iff_ne_zero.2 fun hc => hi (Fin.ext hc)
    simp only [Matrix.of_apply, Fin.val_last]
    rw [h i h1 i.2]
    ring
  · simp

/-- Subtracting row `0` from row `1`. -/
lemma detN_sub_row {n : ℕ} (A : ℕ → ℕ → S) :
    detN (n + 2) A = detN (n + 2) fun i j => if i = 1 then A 1 j - A 0 j else A i j := by
  unfold detN
  rw [← Matrix.det_updateRow_add_smul_self _ (show (1 : Fin (n + 2)) ≠ 0 by simp) (-1)]
  congr 1
  ext i j
  by_cases hi : i = 1
  · subst hi; simp [sub_eq_add_neg]
  · have : (i : ℕ) ≠ 1 := fun hc => hi (Fin.ext (by simpa using hc))
    simp [Matrix.updateRow_ne hi, this]

/-- Elimination with a constant row `1`, when the last column is supported in rows `0` and `1`. -/
lemma detN_const_row {n : ℕ} {A : ℕ → ℕ → S} (k : S) (h1 : ∀ j < n + 2, A 1 j = k)
    (h : ∀ i, 2 ≤ i → i < n + 2 → A i (n + 1) = 0) :
    detN (n + 2) A = (-1) ^ n * k *
      detN (n + 1) fun i j => if i = 0 then A 0 j - A 0 (n + 1) else A (i + 1) j := by
  let A₁ : ℕ → ℕ → S := fun i j => if i = 1 then 1 else A i j
  let A₂ : ℕ → ℕ → S := fun i j => if i = 0 then A 0 j - A 0 (n + 1) else A₁ i j
  have e1 : detN (n + 2) A = k * detN (n + 2) A₁ := by
    have g1 : (Matrix.of fun i j : Fin (n + 2) => A i j) =
        (Matrix.of fun i j : Fin (n + 2) => A₁ i j).updateRow 1 (k • fun _ => 1) := by
      ext i j
      by_cases hi : i = 1
      · subst hi
        simp [h1 j j.2]
      · have : (i : ℕ) ≠ 1 := fun hc => hi (Fin.ext (by simpa using hc))
        simp [Matrix.updateRow_ne hi, A₁, this]
    have g2 : (Matrix.of fun i j : Fin (n + 2) => A₁ i j).updateRow 1 (fun _ => 1) =
        Matrix.of fun i j : Fin (n + 2) => A₁ i j := by
      ext i j
      by_cases hi : i = 1
      · subst hi; simp [A₁]
      · simp [Matrix.updateRow_ne hi]
    unfold detN
    rw [g1, Matrix.det_updateRow_smul, g2]
  have e2 : detN (n + 2) A₁ = detN (n + 2) A₂ := by
    unfold detN
    rw [← Matrix.det_updateRow_add_smul_self _ (show (0 : Fin (n + 2)) ≠ 1 by simp)
      (-A 0 (n + 1))]
    congr 1
    ext i j
    by_cases hi : i = 0
    · subst hi; simp [A₁, A₂, sub_eq_add_neg]
    · simp [A₂, hi]
  have e3 : detN (n + 2) A₂ = (-1) ^ n *
      detN (n + 1) fun i j => if i = 0 then A 0 j - A 0 (n + 1) else A (i + 1) j := by
    unfold detN
    rw [Matrix.det_succ_column _ (Fin.last (n + 1)), sum_eq_single 1]
    · have : ((-1 : S)) ^ (((1 : Fin (n + 2)) : ℕ) + ((Fin.last (n + 1) : Fin (n + 2)) : ℕ)) =
          (-1) ^ n := by
        simp only [Fin.val_one, Fin.val_last]
        rw [show 1 + (n + 1) = n + 2 by omega, pow_add]; simp
      rw [this]
      congr 1
      · simp [A₂, A₁]
      · congr 1
        ext i j
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [A₂]
        · have h3 : (1 : Fin (n + 2)).succAbove i.succ = i.succ.succ := by
            rw [Fin.succAbove_of_le_castSucc]
            rw [Fin.le_def]; simp
          simp [A₂, A₁, h3]
    · intro i _ hi
      have h2 : (i : ℕ) ≠ 1 := fun hc => hi (Fin.ext (by simpa using hc))
      simp only [Matrix.of_apply, Fin.val_last, A₂, A₁]
      by_cases h0 : (i : ℕ) = 0
      · simp [h0]
      · rw [if_neg h0, if_neg h2, h i (by omega) i.2]; ring
    · simp
  rw [e1, e2, e3]
  ring

/-- `φ(x) = α₀ + α₁ x`. -/
def lin (α₀ α₁ x : S) : S := α₀ + α₁ * x

/-- The matrix `L_n` of the proof, with top row `α₁ (v_j - w)`. -/
def bordered (α₀ α₁ w : S) (u v : ℕ → S) (n : ℕ) (i j : ℕ) : S :=
  if i = 0 then α₁ * (v j - w) else if i + j ≤ n then lin α₀ α₁ (u i + v j) else 0

lemma detN_bordered_step (α₀ α₁ w : S) (u v : ℕ → S) (n : ℕ) :
    detN (n + 2) (bordered α₀ α₁ w u v (n + 2)) = (-1) ^ n * lin α₀ α₁ (u 1 + w) *
      detN (n + 1) (bordered α₀ α₁ (v (n + 1)) (fun i => u (i + 1)) v (n + 1)) := by
  rw [detN_sub_row, detN_const_row (lin α₀ α₁ (u 1 + w))]
  · congr 1
    refine detN_congr fun i hi j hj => ?_
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · simp [bordered]; ring
    · have h1 : i ≠ 0 := by omega
      have h2 : (i + 1 + j ≤ n + 2) ↔ (i + j ≤ n + 1) := by omega
      simp only [bordered, h1, if_false, Nat.add_eq_zero_iff, one_ne_zero, and_false,
        Nat.add_eq_right, h2]
  · intro j hj
    have : 1 + j ≤ n + 2 := by omega
    simp only [bordered, if_true, one_ne_zero, if_false, this, lin]
    ring
  · intro i h2 hi
    have h3 : ¬ i + (n + 1) ≤ n + 2 := by omega
    have h4 : i ≠ 1 := by omega
    have h5 : i ≠ 0 := by omega
    simp only [bordered, h3, h4, h5, if_false]

lemma detN_bordered_one (α₀ α₁ w : S) (u v : ℕ → S) (n : ℕ) :
    detN 1 (bordered α₀ α₁ w u v n) = α₁ * (v 0 - w) := by
  unfold detN
  rw [Matrix.det_fin_one]
  simp [bordered]

lemma prod_shift (α₀ α₁ : S) (u v : ℕ → S) (n : ℕ) :
    lin α₀ α₁ (u 2 + v (n + 2)) *
      ∏ i ∈ Ico 2 (n + 2), lin α₀ α₁ (u (i + 1) + v (n + 3 - i)) =
    ∏ i ∈ Ico 2 (n + 3), lin α₀ α₁ (u i + v (n + 4 - i)) := by
  rw [prod_eq_prod_Ico_succ_bot (show 2 < n + 3 by omega)]
  congr 1
  rw [prod_Ico_add' (fun i => lin α₀ α₁ (u i + v (n + 4 - i))) 2 (n + 2) 1 |>.symm]
  refine prod_congr rfl fun i _ => ?_
  rw [show n + 4 - (i + 1) = n + 3 - i by omega]

/-- `det L_n`. -/
lemma detN_bordered (α₀ α₁ : S) (v : ℕ → S) (n : ℕ) : ∀ (w : S) (u : ℕ → S),
    detN (n + 2) (bordered α₀ α₁ w u v (n + 2)) =
      (-1) ^ ((n + 1).choose 2 + 1) * α₁ * (v 1 - v 0) * (lin α₀ α₁ (u 1 + w) *
        ∏ i ∈ Ico 2 (n + 2), lin α₀ α₁ (u i + v (n + 3 - i))) := by
  induction n with
  | zero =>
    intro w u
    rw [detN_bordered_step, detN_bordered_one]
    simp
    ring
  | succ n ih =>
    intro w u
    rw [detN_bordered_step, ih, ← prod_shift]
    have : (n + 1 + 1).choose 2 = (n + 1).choose 2 + (n + 1) := by
      rw [Nat.choose_succ_succ' (n + 1) 1, Nat.choose_one_right]; ring
    rw [this]
    ring

/-- **The determinant identity of `thm:radial-nongeneric`(b)**, in every commutative ring (so in
`ℤ[α₀, α₁, u, v]`). The shape `β = (ℓ, ℓ, ℓ-1, …, 2)` is `i + j ≤ ℓ` with indices from `0`, and the
product over `q = 3, …, ℓ` of `φ(u_q + v_{ℓ+3-q})` runs over `i = q - 1`. -/
theorem det_hessenberg (α₀ α₁ : S) (u v : ℕ → S) {l : ℕ} (hl : 2 ≤ l) :
    (Matrix.of fun i j : Fin l =>
      if (i : ℕ) + j ≤ l then α₀ + α₁ * (u i + v j) else 0).det =
    (-1) ^ ((l + 1).choose 2) * α₁ ^ 2 * (u 1 - u 0) * (v 1 - v 0) *
      ∏ i ∈ Ico 2 l, (α₀ + α₁ * (u i + v (l + 1 - i))) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hl
  change detN (n + 2) (fun i j => if i + j ≤ n + 2 then lin α₀ α₁ (u i + v j) else 0) = _
  have h1 : detN (n + 2) (fun i j => if i + j ≤ n + 2 then lin α₀ α₁ (u i + v j) else 0) =
      (-1) ^ n * (α₁ * (u 1 - u 0)) *
        detN (n + 1) (bordered α₀ α₁ (v (n + 1)) (fun i => u (i + 1)) v (n + 1)) := by
    rw [detN_sub_row, detN_const_row (α₁ * (u 1 - u 0))]
    · congr 1
      refine detN_congr fun i hi j hj => ?_
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · have h2 : 0 + j ≤ n + 2 := by omega
        have h3 : 0 + (n + 1) ≤ n + 2 := by omega
        simp only [bordered, zero_ne_one, if_true, if_false, h2, h3, lin]
        ring
      · have h2 : i ≠ 0 := by omega
        have h3 : (i + 1 + j ≤ n + 2) ↔ (i + j ≤ n + 1) := by omega
        simp only [bordered, h2, if_false, Nat.add_eq_right, h3]
    · intro j hj
      have h2 : 1 + j ≤ n + 2 := by omega
      have h3 : 0 + j ≤ n + 2 := by omega
      simp only [if_true, h2, h3, lin]
      ring
    · intro i h2 hi
      have h3 : ¬ i + (n + 1) ≤ n + 2 := by omega
      have h4 : i ≠ 1 := by omega
      simp only [h3, h4, if_false]
  rw [h1]
  rcases n with _ | n
  · rw [detN_bordered_one]
    norm_num [Nat.choose]
    ring
  · rw [detN_bordered, prod_shift α₀ α₁ u v n]
    have h2 : ((-1 : S)) ^ ((n + 1 + 2 + 1).choose 2) =
        (-1) ^ (n + 1) * (-1) ^ ((n + 1).choose 2 + 1) := by
      have h3 : (n + 1 + 2 + 1).choose 2 = ((n + 1) + ((n + 1).choose 2 + 1)) + 2 * (n + 2) := by
        rw [Nat.choose_succ_succ' (n + 1 + 2) 1, Nat.choose_succ_succ' (n + 2) 1,
          Nat.choose_succ_succ' (n + 1) 1]
        simp only [Nat.choose_one_right]
        ring
      rw [h3, pow_add _ _ (2 * (n + 2)), pow_mul, neg_one_sq, one_pow, mul_one, pow_add]
    rw [h2]
    unfold lin
    ring

end Det

/-! ### Block decomposition of Schoenberg--Whitney shapes for `d = 2` -/

/-- Row `t` (from `0`) of a `k × k` Schoenberg--Whitney shape for `d = 2` has length `k - t` or
`k + 1 - t`, that is `k + 1 - t` or `k + 2 - t` in the paper's numbering; at most `k` columns exist. -/
def IsSWShape (k : ℕ) (β : ℕ → ℕ) : Prop := ∀ t < k, k - t ≤ β t ∧ β t ≤ k + 1 - t ∧ β t ≤ k

/-- The shape of a packing for `d = 2` is of this kind. -/
theorem packing_isSWShape {F : YoungDiagram} {k : ℕ} {i γ : Fin k → ℕ} (hp : IsPacking 2 F k i γ) :
    ∃ β, IsSWShape k β ∧ ∀ t c : Fin k, (i t, γ c.rev) ∈ F ↔ (c : ℕ) < β t := by
  classical
  refine ⟨fun t => if h : ∃ (ht : t < k) (h1 : 1 ≤ t), (i ⟨t, ht⟩, γ ⟨t - 1, by omega⟩) ∈ F
    then k + 1 - t else k - t, fun t ht => ?_, fun t c => ?_⟩
  · dsimp only
    split_ifs with h
    · obtain ⟨-, h1, -⟩ := h; omega
    · omega
  · have hc : (c.rev : ℕ) = k - (c + 1) := Fin.val_rev c
    have ht := t.2
    have hcc := c.2
    have mono : ∀ s s' : Fin k, s ≤ s' → (i t, γ s) ∈ F → (i t, γ s') ∈ F := fun s s' h h' =>
      F.up_left_mem le_rfl (hp.strictAnti.antitone h) h'
    dsimp only
    split_ifs with h
    · obtain ⟨_, h1, h2⟩ := h
      constructor
      · intro h3
        by_contra h4
        have h5 : c.rev ≤ (⟨t - 2, by omega⟩ : Fin k) := by
          exact Fin.le_def.2 (by first | omega | (simp only; omega))
        exact hp.notMem ⟨t - 2, by omega⟩ t (by first | omega | (simp only; omega)) (mono _ _ h5 h3)
      · intro h3
        exact mono _ _ (Fin.le_def.2 (by first | omega | (simp only; omega))) h2
    · constructor
      · intro h3
        by_contra h4
        exact h ⟨ht, by omega, mono _ _ (Fin.le_def.2 (by first | omega | (simp only; omega))) h3⟩
      · intro h3
        exact mono _ _ (by rw [Fin.le_def]; omega) (hp.mem t)

/-- **The block decomposition in `thm:radial-nongeneric`(b).** Split at row `0` and at every row `t`
with `β_t = k - t` (the paper's `β_t = k + 1 - t`). If `s` is a splitting row and `e` is the next one
(or `e = k`), then rows from `s` on vanish in columns from `k - s` on, so the matrix is block
anti-triangular, and the diagonal block on rows `s, …, e - 1` and columns `k - e, …, k - s - 1` of
size `l = e - s` has shape `i + j ≤ l`: a single full cell if `l = 1`, and row lengths
`(l, l, l - 1, …, 2)` if `l ≥ 2`. -/
theorem block_decomposition {k : ℕ} {β : ℕ → ℕ} (hβ : IsSWShape k β) {s e : ℕ} (hse : s < e)
    (hek : e ≤ k) (hs : s = 0 ∨ β s = k - s) (hno : ∀ t, s < t → t < e → β t ≠ k - t) :
    (∀ t c, s ≤ t → t < k → k - s ≤ c → ¬ c < β t) ∧
    ∀ i j, i < e - s → j < e - s → ((k - e) + j < β (s + i) ↔ i + j ≤ e - s) := by
  constructor
  · intro t c h1 h2 h3
    have := hβ t h2
    rcases h1.eq_or_lt with rfl | h4
    · omega
    · omega
  · intro i j hi hj
    have h1 := hβ (s + i) (by omega)
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · rw [add_zero] at h1 ⊢
      omega
    · have := hno (s + i) (by omega) (by omega)
      omega

/-! ### Exact rank -/

section Field

variable {K : Type*} [Field K]

/-- The truncated matrix of `α₀ + α₁ t` on a shape. -/
def trunc (α₀ α₁ : K) (u v : ℕ → K) (β : ℕ → ℕ) (i j : ℕ) : K :=
  if j < β i then lin α₀ α₁ (u i + v j) else 0

/-- Both kinds of active matrix in the elimination are nonsingular. -/
lemma trunc_ne_zero {α₀ α₁ : K} (hα : α₁ ≠ 0) (v : ℕ → K) (n : ℕ) :
    ∀ (u : ℕ → K) (β : ℕ → ℕ), IsSWShape n β → (∀ i < n, ∀ j < n, u i = u j → i = j) →
      (∀ i < n, ∀ j < n, v i = v j → i = j) → (∀ i < n, ∀ j < n, lin α₀ α₁ (u i + v j) ≠ 0) →
      detN n (trunc α₀ α₁ u v β) ≠ 0 ∧
      ∀ w, 0 < n → (∀ j < n, v j ≠ w) → (∀ i < n, lin α₀ α₁ (u i + w) ≠ 0) →
        detN n (fun i j => if i = 0 then α₁ * (v j - w) else trunc α₀ α₁ u v β i j) ≠ 0 := by
  induction n with
  | zero => intro u β _ _ _ _; exact ⟨by simp [detN], fun w h => absurd h (lt_irrefl _)⟩
  | succ n ih =>
    intro u β hβ hu hv hφ
    have hβ' : IsSWShape n fun t => min n (β (t + 1)) := fun t ht => by
      have := hβ (t + 1) (by omega)
      dsimp only
      omega
    have hcon : ∀ i, ∀ j < n, trunc α₀ α₁ (fun i => u (i + 1)) v (fun t => min n (β (t + 1))) i j =
        trunc α₀ α₁ u v β (i + 1) j := by
      intro i j hj
      have : j < min n (β (i + 1)) ↔ j < β (i + 1) := by omega
      simp only [trunc, this]
    obtain ⟨ih1, ih2⟩ := ih (fun i => u (i + 1)) (fun t => min n (β (t + 1))) hβ'
      (fun i hi j hj h => by have := hu _ (by omega) _ (by omega) h; omega)
      (fun i hi j hj h => hv i (by omega) j (by omega) h)
      (fun i hi j hj => hφ _ (by omega) _ (by omega))
    rw [detN_congr fun i _ j hj => hcon i j hj] at ih1
    have hsgn : ((-1 : K)) ^ n ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
    have hb0 := hβ 0 (by omega)
    -- last column supported in the top row
    by_cases hsplit : n = 0 ∨ β 1 = n
    · have hz : ∀ i, 1 ≤ i → i < n + 1 → trunc α₀ α₁ u v β i n = 0 := by
        intro i h1 h2
        have := hβ i h2
        have : ¬ n < β i := by
          rcases h1.eq_or_lt with rfl | h3 <;> omega
        simp only [trunc, this, if_false]
      constructor
      · rw [detN_top hz]
        have h1 : n < β 0 := by omega
        refine mul_ne_zero (mul_ne_zero hsgn ?_) ih1
        simp only [trunc, h1, if_true]
        exact hφ 0 (by omega) n (by omega)
      · intro w _ hw hw'
        rw [detN_top (by
          intro i h1 h2
          rw [if_neg (by omega)]
          exact hz i h1 h2)]
        refine mul_ne_zero (mul_ne_zero hsgn ?_) ?_
        · simp only [if_true]
          exact mul_ne_zero hα (sub_ne_zero.2 (hw n (by omega)))
        · simpa only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false] using ih1
    · push Not at hsplit
      obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hsplit.1
      have hb1 : β 1 = p + 2 := by have := hβ 1 (by omega); omega
      have hz : ∀ i, 2 ≤ i → i < p + 2 → ¬ p + 1 < β i := by
        intro i h1 h2
        have := hβ i (by omega)
        omega
      have hsgn' : ((-1 : K)) ^ p ≠ 0 := pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)
      have ih3 := ih2 (v (p + 1)) (by omega)
        (fun j hj h => by have := hv _ (by omega) _ (by omega) h; omega)
        (fun i hi => hφ _ (by omega) _ (by omega))
      constructor
      · rw [detN_sub_row, detN_const_row (α₁ * (u 1 - u 0))]
        · refine mul_ne_zero (mul_ne_zero hsgn' (mul_ne_zero hα (sub_ne_zero.2 fun h => ?_))) ?_
          · have := hu 1 (by omega) 0 (by omega) h; omega
          · convert ih3 using 1
            refine detN_congr fun i hi j hj => ?_
            rcases Nat.eq_zero_or_pos i with rfl | h0
            · have h1 : j < β 0 := by omega
              have h2 : p + 1 < β 0 := by omega
              simp only [trunc, zero_ne_one, if_true, if_false, h1, h2, lin]
              ring
            · have h2 : i ≠ 0 := by omega
              simp only [h2, if_false, Nat.add_eq_right]
              exact (hcon i j hj).symm
        · intro j hj
          have h1 : j < β 0 := by omega
          have h2 : j < β 1 := by omega
          simp only [trunc, if_true, h1, h2, lin]
          ring
        · intro i h1 h2
          have h3 : i ≠ 1 := by omega
          simp only [trunc, h3, if_false, hz i h1 h2]
      · intro w _ hw hw'
        rw [detN_sub_row, detN_const_row (lin α₀ α₁ (u 1 + w))]
        · refine mul_ne_zero (mul_ne_zero hsgn' (hw' 1 (by omega))) ?_
          convert ih3 using 1
          refine detN_congr fun i hi j hj => ?_
          rcases Nat.eq_zero_or_pos i with rfl | h0
          · simp only [zero_ne_one, if_true, if_false]
            ring
          · have h2 : i ≠ 0 := by omega
            simp only [h2, if_false, Nat.add_eq_right, Nat.add_eq_zero_iff, one_ne_zero,
              and_false]
            exact (hcon i j hj).symm
        · intro j hj
          have h2 : j < β 1 := by omega
          simp only [trunc, if_true, one_ne_zero, if_false, h2, lin]
          ring
        · intro i h1 h2
          have h3 : i ≠ 1 := by omega
          have h4 : i ≠ 0 := by omega
          simp only [trunc, h3, h4, if_false, hz i h1 h2]

/-- **Theorem `thm:radial-nongeneric`(b), exact rank.** Over any field, for distinct `u_i`, distinct
`v_j` and `α₁ ≠ 0`, if `α₀ + α₁ t` has no root on the full sumset `{u_i + v_j}` then `A(φ)` has rank
`κ_2(F)`. -/
theorem rank_linear {N M : ℕ} {F : YoungDiagram} (hF : HasSize F N M) {u : Fin N → K}
    {v : Fin M → K} (hu : Function.Injective u) (hv : Function.Injective v) {α₀ α₁ : K}
    (hα : α₁ ≠ 0) (hφ : ∀ i j, (C α₀ + C α₁ * X : K[X]).eval (u i + v j) ≠ 0) :
    (kernel F (C α₀ + C α₁ * X) u v).rank = kappa 2 F := by
  classical
  have hdeg : (C α₀ + C α₁ * X : K[X]).natDegree ≤ 1 := by
    rw [add_comm]; exact natDegree_linear_le
  have hup := rank_le_kappa 1 F _ hdeg u v
  refine le_antisymm (hup.1.trans hup.2) ?_
  obtain ⟨k, hk, i, γ, hp⟩ : ∃ k, k = kappa 2 F ∧ ∃ i γ, IsPacking 2 F k i γ :=
    ⟨_, rfl, by rw [kappa_eq_C]; exact exists_packing_eq_C 2 F⟩
  rw [← hk]
  have hin : ∀ t, i t < N ∧ γ t < M := fun t => by
    have h1 := hp.mem t
    rw [← hF.rows, ← hF.cols]
    exact ⟨YoungDiagram.mem_iff_lt_colLen.1 (F.up_left_mem le_rfl (Nat.zero_le _) h1),
      YoungDiagram.mem_iff_lt_rowLen.1 (F.up_left_mem (Nat.zero_le _) le_rfl h1)⟩
  let I : Fin k → Fin N := fun t => ⟨i t, (hin t).1⟩
  let J : Fin k → Fin M := fun t => ⟨γ t.rev, (hin _).2⟩
  have hI : Function.Injective I := fun s t h => hp.strictMono.injective (by simpa [I] using h)
  have hJ : Function.Injective J := fun s t h =>
    Fin.rev_injective (hp.strictAnti.injective (by simpa [J] using h))
  obtain ⟨β, hβ, hmem⟩ := packing_isSWShape hp
  let U : ℕ → K := fun t => if h : t < k then u (I ⟨t, h⟩) else 0
  let V : ℕ → K := fun t => if h : t < k then v (J ⟨t, h⟩) else 0
  have hU : ∀ t (h : t < k), U t = u (I ⟨t, h⟩) := fun t h => dif_pos h
  have hV : ∀ t (h : t < k), V t = v (J ⟨t, h⟩) := fun t h => dif_pos h
  have hdet := (trunc_ne_zero (α₀ := α₀) hα V k U β hβ
    (fun s hs t ht h => by
      rw [hU s hs, hU t ht] at h
      simpa using hI (hu h))
    (fun s hs t ht h => by
      rw [hV s hs, hV t ht] at h
      simpa using hJ (hv h))
    (fun s hs t ht => by
      rw [hU s hs, hV t ht]
      simpa [lin] using hφ (I ⟨s, hs⟩) (J ⟨t, ht⟩))).1
  have heq : detN k (trunc α₀ α₁ U V β) =
      ((kernel F (C α₀ + C α₁ * X) u v).submatrix I J).det := by
    unfold detN
    congr 1
    ext s t
    have h1 : ((I s : ℕ), (J t : ℕ)) ∈ F ↔ (t : ℕ) < β s := hmem s t
    simp only [Matrix.of_apply, Matrix.submatrix_apply, kernel, trunc, h1, hU s s.2, hV t t.2, lin]
    simp
  rw [heq] at hdet
  have h3 := Matrix.rank_of_det_ne_zero hdet
  rw [Fintype.card_fin] at h3
  exact h3.ge.trans (Matrix.rank_submatrix_le _ _ _)

/-- Over an ordered field with nonnegative `u_i, v_j`, every positive-coefficient linear polynomial
attains `κ_2(F)`; the paper states this over `ℝ`. -/
theorem rank_linear_pos {N M : ℕ} {F : YoungDiagram} (hF : HasSize F N M) {u : Fin N → ℝ}
    {v : Fin M → ℝ} (hu : Function.Injective u) (hv : Function.Injective v) (hu0 : ∀ i, 0 ≤ u i)
    (hv0 : ∀ j, 0 ≤ v j) {α₀ α₁ : ℝ} (h0 : 0 < α₀) (h1 : 0 < α₁) :
    (kernel F (C α₀ + C α₁ * X) u v).rank = kappa 2 F :=
  rank_linear hF hu hv h1.ne' fun i j => by
    have := mul_nonneg h1.le (add_nonneg (hu0 i) (hv0 j))
    simp only [eval_add, eval_C, eval_mul, eval_X]
    positivity

end Field

/-! ### Disks -/

/-- `thm:radial-nongeneric`(b) for disks: the rank is `κ_2(D̃_ρ(a, b))`. -/
theorem eRank_radial_linear {ρ a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) (L : Type*) [Field L] [Algebra (centreField a b) L]
    {α₀ α₁ : L} (hα : α₁ ≠ 0)
    (hφ : ∀ i < numRows ρ a b, ∀ j < numCols ρ a b, (C α₀ + C α₁ * X : L[X]).eval
      (algebraMap (centreField a b) L (rowSq a b i) +
        algebraMap (centreField a b) L (colSq a b j)) ≠ 0) :
    (radial L (C α₀ + C α₁ * X) ρ a b).eRank = kappa 2 (shape ρ a b) := by
  have inj : ∀ (f : ℕ → centreField a b) (c : ℝ), (∀ k, (f k : ℝ) = foldedDist c k ^ 2) →
      ∀ n, Function.Injective fun i : Fin n => algebraMap (centreField a b) L (f i) := by
    intro f c hf n i j h
    have h1 : f i = f j := (algebraMap (centreField a b) L).injective h
    have h2 : foldedDist c i ^ 2 = foldedDist c j ^ 2 := by rw [← hf, ← hf, h1]
    exact (strictMono_sq c n).injective h2
  rw [eRank_radial L ha hb]
  exact_mod_cast rank_linear (hasSize_shape ρ a b) (inj _ a (fun k => coe_rowSq ha k) _)
    (inj _ b (fun k => coe_colSq hb k) _) hα fun i j => hφ i i.2 j j.2

/-- **Theorem `thm:radial-nongeneric`(b), last clause**: the rank is `min (N, M, B + 1)` for every
integer-radius disk and every uniform-gap real-radius disk. -/
theorem eRank_radial_linear_eq {ρ a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hdisk : (∃ R : ℕ, 1 ≤ R ∧ ρ = R) ∨
      (a ∈ uniformCoord ∧ b ∈ uniformCoord ∧ Real.sqrt (a ^ 2 + b ^ 2) ≤ ρ))
    (L : Type*) [Field L] [Algebra (centreField a b) L] {α₀ α₁ : L} (hα : α₁ ≠ 0)
    (hφ : ∀ i < numRows ρ a b, ∀ j < numCols ρ a b, (C α₀ + C α₁ * X : L[X]).eval
      (algebraMap (centreField a b) L (rowSq a b i) +
        algebraMap (centreField a b) L (colSq a b j)) ≠ 0) :
    (radial L (C α₀ + C α₁ * X) ρ a b).eRank =
      (min (numRows ρ a b) (min (numCols ρ a b) (B (shape ρ a b) + 1)) : ℕ) := by
  rw [eRank_radial_linear ha hb L hα hφ]
  congr 1
  rcases hdisk with ⟨R, hR, rfl⟩ | ⟨ha', hb', hρ⟩
  · exact disk_reduction_int hR ha hb le_rfl
  · have h0 := numRows_pos_of_sqrt ha hb hρ
    have hδ := delta_uniform ha' hb' h0
    have h1 := zero_surplus (hasSize_shape ρ a b) h0 hδ (d := 2) (by omega)
    rw [h1.1, h1.2, B_eq h0, hδ]
    rfl

/-- Positive coefficients over `ℝ` always qualify. -/
theorem eRank_radial_linear_pos {ρ a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) (1 / 2))
    (hb : b ∈ Set.Icc (0 : ℝ) (1 / 2)) {α₀ α₁ : ℝ} (h0 : 0 < α₀) (h1 : 0 < α₁) :
    (radial ℝ (C α₀ + C α₁ * X) ρ a b).eRank = kappa 2 (shape ρ a b) := by
  refine eRank_radial_linear ha hb ℝ h1.ne' fun i _ j _ => ?_
  change (C α₀ + C α₁ * X : ℝ[X]).eval ((rowSq a b i : ℝ) + (colSq a b j : ℝ)) ≠ 0
  rw [coe_rowSq ha, coe_colSq hb]
  simp only [eval_add, eval_C, eval_mul, eval_X]
  positivity

end LatticeDisk.Radial
