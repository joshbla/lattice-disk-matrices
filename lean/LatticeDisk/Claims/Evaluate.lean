import LatticeDisk.Corners

/-!
# A rank evaluator for disks with rational centres

`rankEval N Q p q n` computes `rank D_ρ(p/Q, q/Q)` from `N = (Qρ)²` with integer arithmetic only, in
a form the Lean kernel can run quickly. `eRank_disk_eq_rankEval` proves it correct.
-/

namespace LatticeDisk

namespace Eval

/-- The scaled distances `|Qi - p|` in increasing order (with repetition if `p = 0` or `2p = Q`). -/
def sd (Q p k : ℕ) : ℕ :=
  bif Nat.beq (k % 2) 0 then (k / 2) * Q + p else (k / 2 + 1) * Q - p

/-- The first `n` squared scaled column distances, largest first. -/
def ys (Q q : ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 => (sd Q q n) ^ 2 :: ys Q q n

/-- The room `N - s` left by each of the first `n` rows with squared distance `s ≤ N`, largest
first, in front of `acc`. -/
def ts (N Q p : ℕ) : ℕ → List ℕ → List ℕ
  | 0, acc => acc
  | n + 1, acc =>
    bif Nat.ble ((sd Q p n) ^ 2) N then ts N Q p n ((N - (sd Q p n) ^ 2) :: acc)
    else ts N Q p n acc

/-- Drop the entries above `t`. -/
def dropBig (t : ℕ) : List ℕ → List ℕ
  | [] => []
  | y :: Y => bif Nat.ble y t then y :: Y else dropBig t Y

/-- Count the distinct largest occupied columns, row by row. -/
def go : List ℕ → List ℕ → ℕ → ℕ
  | [], _, _ => 0
  | t :: T, Y, prev => match dropBig t Y with
    | [] => 0
    | y :: Y' => bif Nat.beq y prev then go T (y :: Y') y else Nat.succ (go T (y :: Y') y)

/-- The rank of `D_ρ(p/Q, q/Q)`, where `N = (Qρ)²` and the first `n` distances suffice. -/
def rankEval (N Q p q n : ℕ) : ℕ := go (ts N Q p n []) (ys Q q n) (N + 1)

/-! ### Correctness -/

lemma sd_two_mul (Q p m : ℕ) : sd Q p (2 * m) = m * Q + p := by
  have h1 : 2 * m % 2 = 0 := by omega
  have h2 : 2 * m / 2 = m := by omega
  simp [sd, h1, h2]

lemma sd_two_mul_add_one (Q p m : ℕ) : sd Q p (2 * m + 1) = (m + 1) * Q - p := by
  have h1 : (2 * m + 1) % 2 = 1 := by omega
  have h2 : (2 * m + 1) / 2 = m := by omega
  rw [sd, h1, h2]; rfl

lemma sd_mono {Q p : ℕ} (hp : 2 * p ≤ Q) : Monotone (sd Q p) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · rw [sd_two_mul, sd_two_mul_add_one, Nat.add_mul]; omega
  · rw [sd_two_mul_add_one, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, sd_two_mul]; omega

lemma le_sd {Q p : ℕ} (hp : 2 * p ≤ Q) {n k : ℕ} (hk : n ≤ k) : n / 2 * Q ≤ sd Q p k := by
  refine le_trans ?_ (sd_mono hp hk)
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · rw [sd_two_mul, show 2 * m / 2 = m by omega]; omega
  · rw [sd_two_mul_add_one, show (2 * m + 1) / 2 = m by omega, Nat.add_mul]; omega

lemma exists_sd (Q p : ℕ) (hp : 2 * p ≤ Q) (i : ℤ) : ∃ k, ((Q : ℤ) * i - p).natAbs = sd Q p k := by
  rcases le_or_gt i 0 with h | h
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = -m := ⟨i.natAbs, by omega⟩
    refine ⟨2 * m, ?_⟩
    rw [sd_two_mul, show (Q : ℤ) * -(m : ℤ) - p = -((m * Q + p : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_neg, Int.natAbs_natCast]
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, i = m + 1 := ⟨(i - 1).natAbs, by omega⟩
    refine ⟨2 * m + 1, ?_⟩
    have h1 : p ≤ (m + 1) * Q := by rw [Nat.add_mul]; omega
    rw [sd_two_mul_add_one, show (Q : ℤ) * ((m : ℤ) + 1) - p = (((m + 1) * Q - p : ℕ) : ℤ) by
      push_cast [Nat.cast_sub h1]; ring, Int.natAbs_natCast]

lemma exists_int (Q p : ℕ) (hp : 2 * p ≤ Q) (k : ℕ) : ∃ i : ℤ, ((Q : ℤ) * i - p).natAbs = sd Q p k := by
  rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
  · refine ⟨-m, ?_⟩
    rw [sd_two_mul, show (Q : ℤ) * -(m : ℤ) - p = -((m * Q + p : ℕ) : ℤ) by push_cast; ring,
      Int.natAbs_neg, Int.natAbs_natCast]
  · refine ⟨m + 1, ?_⟩
    have h1 : p ≤ (m + 1) * Q := by rw [Nat.add_mul]; omega
    rw [sd_two_mul_add_one, show (Q : ℤ) * ((m : ℤ) + 1) - p = (((m + 1) * Q - p : ℕ) : ℤ) by
      push_cast [Nat.cast_sub h1]; ring, Int.natAbs_natCast]

lemma mem_ys {Q q n y : ℕ} : y ∈ ys Q q n ↔ ∃ k < n, y = (sd Q q k) ^ 2 := by
  induction n with
  | zero => simp [ys]
  | succ n ih =>
    simp only [ys, List.mem_cons, ih, Nat.lt_succ_iff_lt_or_eq]
    constructor
    · rintro (h | ⟨k, hk, h⟩)
      · exact ⟨n, Or.inr rfl, h⟩
      · exact ⟨k, Or.inl hk, h⟩
    · rintro ⟨k, hk | rfl, h⟩
      · exact Or.inr ⟨k, hk, h⟩
      · exact Or.inl h

lemma ys_sorted {Q q : ℕ} (hq : 2 * q ≤ Q) (n : ℕ) : (ys Q q n).Pairwise (· ≥ ·) := by
  induction n with
  | zero => exact List.Pairwise.nil
  | succ n ih =>
    refine List.pairwise_cons.2 ⟨fun y hy => ?_, ih⟩
    obtain ⟨k, hk, rfl⟩ := mem_ys.1 hy
    exact Nat.pow_le_pow_left (sd_mono hq hk.le) 2

lemma mem_ts {N Q p n t : ℕ} {acc : List ℕ} : t ∈ ts N Q p n acc ↔
    t ∈ acc ∨ ∃ k < n, (sd Q p k) ^ 2 ≤ N ∧ t = N - (sd Q p k) ^ 2 := by
  induction n generalizing acc with
  | zero => simp [ts]
  | succ n ih =>
    simp only [ts, Nat.lt_succ_iff_lt_or_eq]
    cases h : Nat.ble ((sd Q p n) ^ 2) N with
    | true =>
      have h' := Nat.le_of_ble_eq_true h
      rw [cond_true, ih, List.mem_cons]
      constructor
      · rintro ((h1 | h1) | ⟨k, hk, h1⟩)
        · exact Or.inr ⟨n, Or.inr rfl, h', h1⟩
        · exact Or.inl h1
        · exact Or.inr ⟨k, Or.inl hk, h1⟩
      · rintro (h1 | ⟨k, hk | rfl, h1, h2⟩)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr ⟨k, hk, h1, h2⟩
        · exact Or.inl (Or.inl h2)
    | false =>
      have h' : ¬ (sd Q p n) ^ 2 ≤ N := fun h1 => by
        rw [Nat.ble_eq_true_of_le h1] at h; exact Bool.noConfusion h
      rw [cond_false, ih]
      constructor
      · rintro (h1 | ⟨k, hk, h1⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨k, Or.inl hk, h1⟩
      · rintro (h1 | ⟨k, hk | rfl, h1, h2⟩)
        · exact Or.inl h1
        · exact Or.inr ⟨k, hk, h1, h2⟩
        · exact absurd h1 h'

lemma ts_sorted {N Q p : ℕ} (hp : 2 * p ≤ Q) (n : ℕ) : ∀ acc : List ℕ, acc.Pairwise (· ≥ ·) →
    (∀ k < n, ∀ a ∈ acc, a ≤ N - (sd Q p k) ^ 2) → (ts N Q p n acc).Pairwise (· ≥ ·) := by
  induction n with
  | zero => exact fun acc h _ => h
  | succ n ih =>
    intro acc h1 h2
    simp only [ts]
    cases Nat.ble ((sd Q p n) ^ 2) N with
    | true =>
      refine ih _ (List.pairwise_cons.2 ⟨fun a ha => h2 n (Nat.lt_succ_self n) a ha, h1⟩) ?_
      intro k hk a ha
      rcases List.mem_cons.1 ha with rfl | ha
      · exact Nat.sub_le_sub_left (Nat.pow_le_pow_left (sd_mono hp hk.le) 2) N
      · exact h2 k (hk.trans (Nat.lt_succ_self n)) a ha
    | false => exact ih _ h1 fun k hk => h2 k (hk.trans (Nat.lt_succ_self n))

lemma dropBig_cons_le {t y : ℕ} {Y : List ℕ} (h : y ≤ t) : dropBig t (y :: Y) = y :: Y := by
  simp [dropBig, Nat.ble_eq_true_of_le h]

lemma dropBig_cons_gt {t y : ℕ} {Y : List ℕ} (h : t < y) : dropBig t (y :: Y) = dropBig t Y := by
  have : Nat.ble y t = false := by
    cases h1 : Nat.ble y t
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true h1) (not_le.2 h)
  simp [dropBig, this]

/-- The largest entry at most `t`. -/
def top (t : ℕ) (Y : List ℕ) : Option ℕ := (dropBig t Y).head?

lemma dropBig_dropBig {t t' : ℕ} (h : t' ≤ t) (Y : List ℕ) :
    dropBig t' (dropBig t Y) = dropBig t' Y := by
  induction Y with
  | nil => rfl
  | cons y Y ih =>
    rcases le_or_gt y t with h1 | h1
    · rw [dropBig_cons_le h1]
    · rw [dropBig_cons_gt h1, ih, dropBig_cons_gt (h.trans_lt h1)]

lemma dropBig_sorted {t : ℕ} {Y : List ℕ} (hY : Y.Pairwise (· ≥ ·)) :
    (dropBig t Y).Pairwise (· ≥ ·) := by
  induction Y with
  | nil => exact List.Pairwise.nil
  | cons y Y ih =>
    rcases le_or_gt y t with h1 | h1
    · rwa [dropBig_cons_le h1]
    · rw [dropBig_cons_gt h1]; exact ih (List.pairwise_cons.1 hY).2

lemma top_eq_some {t h : ℕ} {Y : List ℕ} (hY : Y.Pairwise (· ≥ ·)) (e : top t Y = some h) :
    h ∈ Y ∧ h ≤ t ∧ ∀ y ∈ Y, y ≤ t → y ≤ h := by
  induction Y with
  | nil => simp [top, dropBig] at e
  | cons y Y ih =>
    obtain ⟨h1, h2⟩ := List.pairwise_cons.1 hY
    rcases le_or_gt y t with h3 | h3
    · rw [top, dropBig_cons_le h3, List.head?_cons, Option.some_inj] at e
      subst e
      refine ⟨List.mem_cons_self, h3, fun z hz _ => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · exact le_rfl
      · exact h1 z hz
    · rw [top, dropBig_cons_gt h3] at e
      obtain ⟨h4, h5, h6⟩ := ih h2 e
      refine ⟨List.mem_cons_of_mem _ h4, h5, fun z hz hzt => ?_⟩
      rcases List.mem_cons.1 hz with rfl | hz
      · omega
      · exact h6 z hz hzt

lemma exists_top {t y : ℕ} {Y : List ℕ} (hy : y ∈ Y) (h : y ≤ t) : ∃ h, top t Y = some h := by
  induction Y with
  | nil => simp at hy
  | cons z Y ih =>
    rcases le_or_gt z t with h1 | h1
    · exact ⟨z, by rw [top, dropBig_cons_le h1, List.head?_cons]⟩
    · rcases List.mem_cons.1 hy with rfl | hy
      · omega
      · rw [top, dropBig_cons_gt h1]; exact ih hy

/-- `go` counts the distinct values of `top`. -/
lemma go_eq (T : List ℕ) : ∀ (Y : List ℕ) (prev : ℕ), T.Pairwise (· ≥ ·) → Y.Pairwise (· ≥ ·) →
    (∀ t ∈ T, ∀ h, top t Y = some h → h ≤ prev) →
    go T Y prev = ((T.filterMap fun t => top t Y).toFinset.erase prev).card := by
  induction T with
  | nil => intros; simp [go]
  | cons t T ih =>
    intro Y prev hT hY hprev
    obtain ⟨hT1, hT2⟩ := List.pairwise_cons.1 hT
    have hsub : ∀ t' ∈ T, top t' (dropBig t Y) = top t' Y := fun t' ht' => by
      rw [top, dropBig_dropBig (hT1 t' ht'), top]
    rw [go]
    cases hd : dropBig t Y with
    | nil =>
      have h1 : ∀ t' ∈ t :: T, top t' Y = none := by
        intro t' ht'
        rcases List.mem_cons.1 ht' with rfl | ht'
        · rw [top, hd]; rfl
        · rw [← hsub t' ht', hd]; rfl
      rw [List.filterMap_eq_nil_iff.2 h1]
      simp
    | cons y Y' =>
      have htop : top t Y = some y := by rw [top, hd]; rfl
      have hYs := dropBig_sorted (t := t) hY
      rw [hd] at hYs hsub
      have hle : ∀ z ∈ y :: Y', z ≤ y := fun z hz => by
        rcases List.mem_cons.1 hz with rfl | hz
        · exact le_rfl
        · exact (List.pairwise_cons.1 hYs).1 z hz
      have h1 := ih (y :: Y') y hT2 hYs fun t' _ h e => hle h (top_eq_some hYs e).1
      rw [List.filterMap_congr hsub] at h1
      have h2 : ((t :: T).filterMap fun t => top t Y).toFinset =
          insert y (T.filterMap fun t => top t Y).toFinset := by
        rw [List.filterMap_cons_some (f := fun t => top t Y) htop, List.toFinset_cons]
      rw [h2]
      dsimp only
      have hyprev := hprev t List.mem_cons_self y htop
      by_cases he : y = prev
      · subst he
        rw [Nat.beq_refl, cond_true, h1, Finset.erase_insert_eq_erase]
      · have h3 : Nat.beq y prev = false := by
          cases h4 : Nat.beq y prev
          · rfl
          · exact absurd (Nat.eq_of_beq_eq_true h4) he
        have h5 : prev ∉ insert y (T.filterMap fun t => top t Y).toFinset := by
          rw [Finset.mem_insert, List.mem_toFinset, List.mem_filterMap]
          rintro (h6 | ⟨t', ht', h6⟩)
          · exact he h6.symm
          · rw [← hsub t' ht'] at h6
            have := hle _ (top_eq_some hYs h6).1
            omega
        rw [h3, cond_false, h1, Finset.erase_eq_of_notMem h5, Nat.succ_eq_add_one,
          ← Finset.card_insert_of_notMem (Finset.notMem_erase y _)]
        congr 1
        ext z
        by_cases hz : z = y <;> simp [hz]

end Eval

open Eval in
/-- The evaluator computes the rank over every field. -/
theorem eRank_disk_eq_rankEval (F : Type*) [Field F] {N Q p q n : ℕ} (hQ : 0 < Q) (hp : 2 * p ≤ Q)
    (hq : 2 * q ≤ Q) {ρ : ℝ} (hρ : ((Q : ℝ) * ρ) ^ 2 = N) (hn : N < (n / 2 * Q) ^ 2) :
    (disk F ρ (p / Q) (q / Q)).eRank = rankEval N Q p q n := by
  classical
  set f : ℤ → ℕ := fun i => ((Q : ℤ) * i - p).natAbs ^ 2 with hf
  set g : ℤ → ℕ := fun j => ((Q : ℤ) * j - q).natAbs ^ 2 with hg
  have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hmem : ∀ i j : ℤ, (i, j) ∈ support ρ (p / Q) (q / Q) ↔ f i + g j ≤ N := by
    intro i j
    have h1 : ((f i + g j : ℕ) : ℝ) = (Q : ℝ) ^ 2 * (((i : ℝ) - p / Q) ^ 2 + ((j : ℝ) - q / Q) ^ 2) := by
      have e1 : ((f i : ℕ) : ℤ) = ((Q : ℤ) * i - p) ^ 2 := by simp [hf, sq_abs]
      have e2 : ((g j : ℕ) : ℤ) = ((Q : ℤ) * j - q) ^ 2 := by simp [hg, sq_abs]
      have e1' : ((f i : ℕ) : ℝ) = ((Q : ℝ) * i - p) ^ 2 := by exact_mod_cast e1
      have e2' : ((g j : ℕ) : ℝ) = ((Q : ℝ) * j - q) ^ 2 := by exact_mod_cast e2
      push_cast
      rw [e1', e2']
      field_simp
    rw [← Nat.cast_le (α := ℝ), h1, ← hρ, mul_pow, mul_le_mul_iff_right₀ (by positivity)]
    rfl
  have hbig : ∀ {r k : ℕ}, 2 * r ≤ Q → (sd Q r k) ^ 2 ≤ N → k < n := by
    intro r k hr h
    by_contra! hk
    have := Nat.pow_le_pow_left (le_sd hr hk) 2
    omega
  set Y := ys Q q n
  have hYs : Y.Pairwise (· ≥ ·) := ys_sorted hq n
  have hgY : ∀ j, g j ≤ N → g j ∈ Y := fun j hj => by
    obtain ⟨k, hk⟩ := exists_sd Q q hq j
    have : g j = (sd Q q k) ^ 2 := by rw [hg]; simp only [hk]
    exact mem_ys.2 ⟨k, hbig hq (this ▸ hj), this⟩
  have hYg : ∀ y ∈ Y, ∃ j, g j = y := fun y hy => by
    obtain ⟨k, -, rfl⟩ := mem_ys.1 hy
    obtain ⟨j, hj⟩ := exists_int Q q hq k
    exact ⟨j, by rw [hg]; simp only [hj]⟩
  set H := ((ts N Q p n []).filterMap fun t => top t Y).toFinset with hH
  have hHmem : ∀ h, h ∈ H ↔ ∃ i, f i ≤ N ∧ top (N - f i) Y = some h := by
    intro h
    rw [hH, List.mem_toFinset, List.mem_filterMap]
    constructor
    · rintro ⟨t, ht, h1⟩
      rcases mem_ts.1 ht with ht | ⟨k, -, h2, rfl⟩
      · simp at ht
      · obtain ⟨i, hi⟩ := exists_int Q p hp k
        have : f i = (sd Q p k) ^ 2 := by rw [hf]; simp only [hi]
        exact ⟨i, this ▸ h2, this ▸ h1⟩
    · rintro ⟨i, h1, h2⟩
      obtain ⟨k, hk⟩ := exists_sd Q p hp i
      have : f i = (sd Q p k) ^ 2 := by rw [hf]; simp only [hk]
      exact ⟨_, mem_ts.2 (Or.inr ⟨k, hbig hp (this ▸ h1), this ▸ h1, by rw [this]⟩), h2⟩
  let row : ℕ → ℤ → F := fun h j => if g j ≤ h then 1 else 0
  have hrow : ∀ i h, f i ≤ N → top (N - f i) Y = some h → (disk F ρ (p / Q) (q / Q)).row i = row h := by
    intro i h h1 h2
    obtain ⟨h3, h4, h5⟩ := top_eq_some hYs h2
    ext j
    simp only [Matrix.row, disk, hmem, row]
    refine if_congr ⟨fun h6 => h5 _ (hgY j (by omega)) (by omega), fun h6 => by omega⟩ rfl rfl
  have himg : nonemptyRows F ρ (p / Q) (q / Q) = row '' (H : Set ℕ) := by
    ext v
    constructor
    · rintro ⟨⟨i, rfl⟩, h0⟩
      obtain ⟨j, hj⟩ := Function.ne_iff.1 h0
      have h1 := (hmem i j).1 ((disk_apply_ne_zero F).1 hj)
      obtain ⟨h, h2⟩ := exists_top (t := N - f i) (hgY j (by omega)) (by omega)
      exact ⟨h, (hHmem h).2 ⟨i, by omega, h2⟩, (hrow i h (by omega) h2).symm⟩
    · rintro ⟨h, hh, rfl⟩
      obtain ⟨i, h1, h2⟩ := (hHmem h).1 hh
      refine ⟨⟨i, hrow i h h1 h2⟩, fun h0 => ?_⟩
      obtain ⟨j, hj⟩ := hYg h (top_eq_some hYs h2).1
      have := congrFun h0 j
      simp only [row, hj, le_refl, if_true, Pi.zero_apply] at this
      exact one_ne_zero this
  have hinj : Set.InjOn row (H : Set ℕ) := by
    have key : ∀ h ∈ H, ∀ h' ∈ H, row h = row h' → h ≤ h' := by
      intro h hh h' _ e
      obtain ⟨i, h1, h2⟩ := (hHmem h).1 hh
      obtain ⟨j, hj⟩ := hYg h (top_eq_some hYs h2).1
      have := congrFun e j
      simp only [row, hj, le_refl, if_true] at this
      by_contra h3
      rw [if_neg h3] at this
      exact one_ne_zero this
    exact fun h hh h' hh' e => le_antisymm (key h hh h' hh' e) (key h' hh' h hh e.symm)
  have hNH : N + 1 ∉ H := fun h => by
    obtain ⟨i, -, h2⟩ := (hHmem _).1 h
    have := (top_eq_some hYs h2).2.1
    omega
  rw [eRank_disk, ← ncard_nonemptyRows F, himg, Set.ncard_image_of_injOn hinj, Set.ncard_coe_finset,
    ← Finset.erase_eq_of_notMem hNH, rankEval]
  rw [go_eq _ _ _ (ts_sorted hp n [] List.Pairwise.nil (by simp)) hYs]
  intro t ht h e
  have h1 := (top_eq_some hYs e).2.1
  rcases mem_ts.1 ht with ht | ⟨k, -, -, rfl⟩
  · simp at ht
  · omega

end LatticeDisk
