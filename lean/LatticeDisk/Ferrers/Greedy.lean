import LatticeDisk.Ferrers.Duality

/-!
# The greedy recurrence attains the packing number
-/

namespace LatticeDisk.Ferrers

open Finset

variable {m : ℕ} {F : YoungDiagram}

theorem lam_anti (F : YoungDiagram) : Antitone (lam F) :=
  fun _ _ h => F.rowLen_anti _ _ (Nat.sub_le_sub_right h 1)

theorem lam_pos {p : ℕ} (hp : 1 ≤ p) : 0 < lam F p ↔ p ≤ F.colLen 0 := by
  unfold lam
  rw [← lt_colLen]
  omega

theorem lam_le (F : YoungDiagram) (p : ℕ) : lam F p ≤ F.rowLen 0 :=
  F.rowLen_anti _ _ (Nat.zero_le _)

theorem greedy_zero : greedy m F 0 = (0, F.rowLen 0 + 1) := by rw [greedy]

theorem greedy_fst (t : ℕ) : (greedy m F (t + 1)).1 =
    max ((greedy m F t).1 + 1) (sInf {i | 1 ≤ i ∧ lam F i < (greedy m F (t - m)).2}) := by
  rw [greedy]

theorem greedy_snd (t : ℕ) : (greedy m F (t + 1)).2 =
    min ((greedy m F t).2 - 1) (lam F (greedy m F (t + 1)).1) := by
  rw [greedy]

theorem greedy_fst_lt (t : ℕ) : (greedy m F t).1 < (greedy m F (t + 1)).1 := by
  rw [greedy_fst]; exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

theorem greedy_snd_le (t : ℕ) : (greedy m F (t + 1)).2 ≤ (greedy m F t).2 - 1 := by
  rw [greedy_snd]; exact min_le_left _ _

theorem greedy_fst_strictMono : StrictMono fun t => (greedy m F t).1 :=
  strictMono_nat_of_lt_succ greedy_fst_lt

theorem greedy_snd_antitone : Antitone fun t => (greedy m F t).2 :=
  antitone_nat_of_succ_le fun t => (greedy_snd_le t).trans (Nat.sub_le _ _)

/-- If no admissible row is left, the recurrence reports `γ_t = 0`. -/
theorem greedy_snd_eq_zero_of_lt {t : ℕ} (h : F.colLen 0 < (greedy m F (t + 1)).1) :
    (greedy m F (t + 1)).2 = 0 := by
  have h1 := lam_pos (F := F) (p := (greedy m F (t + 1)).1) (by omega)
  rw [greedy_snd]
  omega

theorem greedy_bounds {t : ℕ} (h : 1 ≤ (greedy m F (t + 1)).2) :
    1 ≤ (greedy m F (t + 1)).1 ∧ (greedy m F (t + 1)).1 ≤ F.colLen 0 ∧
      (greedy m F (t + 1)).2 ≤ lam F (greedy m F (t + 1)).1 ∧
      lam F (greedy m F (t + 1)).1 < (greedy m F (t - m)).2 := by
  have h0 := greedy_fst_lt (m := m) (F := F) t
  refine ⟨by omega, ?_, by rw [greedy_snd]; exact min_le_right _ _, ?_⟩
  · by_contra hc
    rw [greedy_snd_eq_zero_of_lt (not_le.1 hc)] at h
    omega
  · have hg : 1 ≤ (greedy m F (t - m)).2 :=
      h.trans (greedy_snd_antitone (show t - m ≤ t + 1 by omega))
    have hne : {i | 1 ≤ i ∧ lam F i < (greedy m F (t - m)).2}.Nonempty := by
      refine ⟨F.colLen 0 + 1, by omega, ?_⟩
      have := lam_pos (F := F) (p := F.colLen 0 + 1) (by omega)
      omega
    refine (lam_anti F ?_).trans_lt (Nat.sInf_mem hne).2
    rw [greedy_fst]
    exact le_max_right _ _

/-- As long as `γ_k ≥ 1`, the first `k` greedy pairs form a packing. -/
theorem greedy_isPacking {k : ℕ} (hk : 1 ≤ (greedy m F k).2) :
    IsPacking (m + 1) F k (fun t => (greedy m F (t + 1)).1 - 1)
      (fun t => (greedy m F (t + 1)).2 - 1) := by
  have hpos : ∀ t ≤ k, 1 ≤ (greedy m F t).2 := fun t ht => hk.trans (greedy_snd_antitone ht)
  refine ⟨fun s t hst => ?_, fun s t hst => ?_, fun t => ?_, fun s t hst => ?_⟩
  · have h1 := greedy_fst_strictMono (m := m) (F := F)
      (show (s : ℕ) + 1 < t + 1 by have : (s : ℕ) < t := hst; omega)
    have h2 := (greedy_bounds (hpos (s + 1) (by omega))).1
    simp only at h1 ⊢
    omega
  · have hst' : (s : ℕ) < t := hst
    have h1 := greedy_snd_antitone (m := m) (F := F) (show (s : ℕ) + 1 ≤ t by omega)
    have h2 := greedy_snd_le (m := m) (F := F) t
    have h3 := hpos (t + 1) (by omega)
    simp only at h1 ⊢
    omega
  · have h1 := hpos (t + 1) (by omega)
    have h2 := (greedy_bounds h1).2.2.1
    rw [YoungDiagram.mem_iff_lt_rowLen]
    unfold lam at h2
    omega
  · have h1 := (greedy_bounds (hpos (t + 1) (by omega))).2.2.2
    rw [show (t : ℕ) - m = s + 1 by omega] at h1
    rw [YoungDiagram.mem_iff_lt_rowLen]
    unfold lam at h1
    omega

/-- The greedy sequence dominates every packing: `i_t ≤ i'_t` and `γ_t ≥ γ'_t`. -/
theorem greedy_dominates {k : ℕ} {i γ : Fin k → ℕ} (hp : IsPacking (m + 1) F k i γ) :
    ∀ t (ht : t < k), (greedy m F (t + 1)).1 ≤ i ⟨t, ht⟩ + 1 ∧
      γ ⟨t, ht⟩ + 1 ≤ (greedy m F (t + 1)).2 := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  have hmem := YoungDiagram.mem_iff_lt_rowLen.1 (hp.mem ⟨t, ht⟩)
  have h1 : (greedy m F (t + 1)).1 ≤ i ⟨t, ht⟩ + 1 := by
    rw [greedy_fst]
    refine max_le ?_ (Nat.sInf_le ⟨by omega, ?_⟩)
    · rcases t with _ | t
      · rw [greedy_zero]; simp
      · have h2 := (ih t (by omega) (by omega)).1
        have h3 : i ⟨t, by omega⟩ < i ⟨t + 1, ht⟩ := hp.strictMono (by simp)
        omega
    · change F.rowLen (i ⟨t, ht⟩ + 1 - 1) < _
      rw [Nat.add_sub_cancel]
      rcases Nat.eq_zero_or_pos (t - m) with h0 | h0
      · rw [h0, greedy_zero]
        exact Nat.lt_succ_of_le (F.rowLen_anti _ _ (Nat.zero_le _))
      · have h2 := (ih (t - m - 1) (by omega) (by omega)).2
        have h3 := hp.notMem ⟨t - m - 1, by omega⟩ ⟨t, ht⟩ (by simp only; omega)
        rw [YoungDiagram.mem_iff_lt_rowLen] at h3
        rw [show t - m - 1 + 1 = t - m by omega] at h2
        omega
  refine ⟨h1, ?_⟩
  rw [greedy_snd]
  refine le_min ?_ ?_
  · rcases t with _ | t
    · rw [greedy_zero]
      have := F.rowLen_anti 0 (i ⟨0, ht⟩) (Nat.zero_le _)
      simp only
      omega
    · have h2 := (ih t (by omega) (by omega)).2
      have h3 : γ ⟨t + 1, ht⟩ < γ ⟨t, by omega⟩ := hp.strictAnti (by simp)
      omega
  · have h2 := lam_anti F h1
    change F.rowLen (i ⟨t, ht⟩ + 1 - 1) ≤ _ at h2
    rw [Nat.add_sub_cancel] at h2
    omega

/-- The greedy recurrence runs for exactly `κ_{m+1}(F)` steps. -/
theorem greedy_snd_pos_iff (t : ℕ) : 1 ≤ (greedy m F t).2 ↔ t ≤ kappa (m + 1) F := by
  constructor
  · exact fun h => (greedy_isPacking h).le_kappa
  · intro h
    refine le_trans ?_ (greedy_snd_antitone h)
    have hex := exists_packing_eq_C (m + 1) F
    rw [← kappa_eq_C] at hex
    obtain ⟨i, γ, hp⟩ := hex
    simp only
    rcases hk : kappa (m + 1) F with _ | k
    · rw [greedy_zero]; simp
    · have := (greedy_dominates hp k (by omega)).2
      omega

/-! ### The single-pass scan -/

theorem getD_map_greedy (t j : ℕ) :
    (((List.range' 1 t).reverse.map (greedy m F)).getD j (0, F.rowLen 0 + 1)) =
      greedy m F (t - j) := by
  rcases Nat.lt_or_ge j t with h | h
  · rw [List.getD_eq_getElem _ _ (by simpa using h)]
    simp only [List.getElem_map, List.getElem_reverse, List.getElem_range', List.length_range']
    congr 1
    omega
  · rw [List.getD_eq_default _ _ (by simpa using h), Nat.sub_eq_zero_of_le h, greedy_zero]

theorem scan_invariant (n : ℕ) : ∃ t, scan m F n = (List.range' 1 t).reverse.map (greedy m F) ∧
    (greedy m F t).1 ≤ n ∧ 1 ≤ (greedy m F t).2 ∧
      (n < (greedy m F (t + 1)).1 ∨ (greedy m F (t + 1)).2 = 0) := by
  induction n with
  | zero =>
    refine ⟨0, by simp [scan], by simp [greedy_zero], by simp [greedy_zero], Or.inl ?_⟩
    have := greedy_fst_lt (m := m) (F := F) 0
    omega
  | succ n ih =>
    obtain ⟨t, h1, h2, h3, h4⟩ := ih
    have hs : scan m F (n + 1) = scanStep m F (scan m F n) (n + 1) := by
      unfold scan
      rw [List.range'_concat, List.foldl_append]
      simp [add_comm]
    have hstep : scan m F (n + 1) =
        if 1 ≤ min ((greedy m F t).2 - 1) (lam F (n + 1)) ∧
          lam F (n + 1) < (greedy m F (t - m)).2
        then (n + 1, min ((greedy m F t).2 - 1) (lam F (n + 1))) :: scan m F n
        else scan m F n := by
      rw [hs, scanStep, h1]
      simp only [getD_map_greedy, Nat.sub_zero]
    by_cases hc : 1 ≤ min ((greedy m F t).2 - 1) (lam F (n + 1)) ∧
          lam F (n + 1) < (greedy m F (t - m)).2
    · have h5 : (greedy m F (t + 1)).1 ≤ n + 1 := by
        rw [greedy_fst]
        exact max_le (by omega) (Nat.sInf_le ⟨by omega, hc.2⟩)
      have h6 : 1 ≤ (greedy m F (t + 1)).2 := by
        rw [greedy_snd]
        exact hc.1.trans (min_le_min_left _ (lam_anti F h5))
      have h7 : (greedy m F (t + 1)).1 = n + 1 := by omega
      refine ⟨t + 1, ?_, h5, h6, Or.inl ?_⟩
      · rw [hstep, if_pos hc, h1, List.range'_concat, List.reverse_append]
        simp only [List.reverse_cons, List.reverse_nil, List.nil_append,
          List.map_cons, List.cons_append]
        congr 1
        rw [show 1 + 1 * t = t + 1 by ring]
        refine Prod.ext h7.symm ?_
        rw [greedy_snd, h7]
      · have := greedy_fst_lt (m := m) (F := F) (t + 1)
        omega
    · refine ⟨t, by rw [hstep, if_neg hc, h1], by omega, h3, ?_⟩
      rcases Nat.eq_zero_or_pos (greedy m F (t + 1)).2 with h0 | h0
      · exact Or.inr h0
      · left
        have h5 : n < (greedy m F (t + 1)).1 := by omega
        by_contra hcon
        have h6 : (greedy m F (t + 1)).1 = n + 1 := by omega
        apply hc
        have h7 := (greedy_bounds h0).2.2.2
        have h8 := greedy_snd (m := m) (F := F) t
        rw [h6] at h7 h8
        exact ⟨by omega, h7⟩

/-- One pass over the `N` rows outputs the whole greedy sequence, newest pair first. -/
theorem scan_eq_greedy (m : ℕ) (F : YoungDiagram) :
    scan m F (F.colLen 0) = (List.range' 1 (kappa (m + 1) F)).reverse.map (greedy m F) := by
  obtain ⟨t, h1, -, h3, h4⟩ := scan_invariant (m := m) (F := F) (F.colLen 0)
  have h5 : (greedy m F (t + 1)).2 = 0 := h4.elim greedy_snd_eq_zero_of_lt id
  have h6 := (greedy_snd_pos_iff (m := m) (F := F) t).1 h3
  have h7 := greedy_snd_pos_iff (m := m) (F := F) (t + 1)
  rw [h1, show t = kappa (m + 1) F by omega]

end LatticeDisk.Ferrers
