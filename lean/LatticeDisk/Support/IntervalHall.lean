import Mathlib

/-!
# Monotone interval Hall criterion (`lem:interval-hall`)

The matching is given by an explicit formula instead of Hall's theorem.
-/

namespace LatticeDisk

/-- The criterion for integer columns, with a strictly decreasing matching. Monotonicity of the
endpoints is not needed when the columns are integers and the block condition is stated as an
inequality between endpoints. -/
lemma interval_hall_int {n : ℕ} (l h : Fin n → ℤ)
    (hblock : ∀ k₁ k₂ : Fin n, k₁ ≤ k₂ → ((k₂ : ℕ) : ℤ) - (k₁ : ℕ) ≤ h k₁ - l k₂) :
    ∃ f : Fin n → ℤ, StrictAnti f ∧ ∀ k, l k ≤ f k ∧ f k ≤ h k := by
  have hne : ∀ k : Fin n, (Finset.Ici k).Nonempty := fun k => ⟨k, by simp⟩
  refine ⟨fun k => (Finset.Ici k).sup' (hne k) fun k' => l k' + ((k' : ℕ) : ℤ) - (k : ℕ),
    fun k₁ k₂ hk => ?_, fun k => ⟨?_, ?_⟩⟩
  · obtain ⟨j, hj, he⟩ := Finset.exists_mem_eq_sup' (hne k₂)
      fun k' : Fin n => l k' + ((k' : ℕ) : ℤ) - (k₂ : ℕ)
    have h1 := Finset.le_sup' (fun k' : Fin n => l k' + ((k' : ℕ) : ℤ) - (k₁ : ℕ))
      (Finset.mem_Ici.2 (hk.le.trans (Finset.mem_Ici.1 hj)))
    have h2 : (k₁ : ℕ) < k₂ := hk
    change (Finset.Ici k₂).sup' _ _ < (Finset.Ici k₁).sup' _ _
    rw [he]
    refine lt_of_lt_of_le ?_ h1
    omega
  · have h1 := Finset.le_sup' (fun k' : Fin n => l k' + ((k' : ℕ) : ℤ) - (k : ℕ))
      (Finset.mem_Ici.2 (le_refl k))
    exact le_trans (by simp) h1
  · refine Finset.sup'_le _ _ fun j hj => ?_
    have := hblock k j (Finset.mem_Ici.1 hj)
    omega

/-- `lem:interval-hall`: rows `1, …, n` adjacent to nonempty column intervals `[l k, h k]` with
nonincreasing endpoints. If every contiguous block of rows `k₁, …, k₂` has
`|[l k₂, h k₁]| ≥ k₂ - k₁ + 1`, there is a matching saturating all rows. -/
theorem interval_hall {β : Type*} [LinearOrder β] [LocallyFiniteOrder β] {n : ℕ}
    (l h : Fin n → β) (hlh : ∀ k, l k ≤ h k) (hl : Antitone l) (hh : Antitone h)
    (hblock : ∀ k₁ k₂ : Fin n, k₁ ≤ k₂ →
      (Finset.Icc k₁ k₂).card ≤ (Finset.Icc (l k₂) (h k₁)).card) :
    ∃ f : Fin n → β, Function.Injective f ∧ ∀ k, f k ∈ Finset.Icc (l k) (h k) := by
  rcases n with _ | n
  · exact ⟨fun k => k.elim0, fun k => k.elim0, fun k => k.elim0⟩
  set W := Finset.Icc (l (Fin.last n)) (h 0) with hW
  have hlW : ∀ k, l k ∈ W := fun k =>
    Finset.mem_Icc.2 ⟨hl (Fin.le_last k), (hlh k).trans (hh (Fin.zero_le k))⟩
  have hhW : ∀ k, h k ∈ W := fun k =>
    Finset.mem_Icc.2 ⟨(hl (Fin.le_last k)).trans (hlh k), hh (Fin.zero_le k)⟩
  let o : Fin W.card ≃o W := W.orderIsoOfFin rfl
  let l' : Fin (n + 1) → Fin W.card := fun k => o.symm ⟨l k, hlW k⟩
  let h' : Fin (n + 1) → Fin W.card := fun k => o.symm ⟨h k, hhW k⟩
  have ho : ∀ k x, l' k ≤ x ↔ l k ≤ (o x).1 := fun k x => by
    rw [show l' k ≤ x ↔ (⟨l k, hlW k⟩ : W) ≤ o x from o.symm_apply_le]; rfl
  have ho' : ∀ k x, x ≤ h' k ↔ (o x).1 ≤ h k := fun k x => by
    rw [show x ≤ h' k ↔ o x ≤ (⟨h k, hhW k⟩ : W) from o.le_symm_apply]; rfl
  obtain ⟨f, hf, hflh⟩ := interval_hall_int (fun k => ((l' k : ℕ) : ℤ)) (fun k => ((h' k : ℕ) : ℤ))
    (fun k₁ k₂ hk => by
      have h1 := hblock k₁ k₂ hk
      have h2 : (Finset.Icc (l k₂) (h k₁)).card ≤ (Finset.Icc (l' k₂) (h' k₁)).card := by
        refine Finset.card_le_card_of_surjOn (fun x => (o x).1) fun y hy => ?_
        rw [Finset.mem_coe, Finset.mem_Icc] at hy
        have hyW : y ∈ W := Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 (hlW k₂)).1.trans hy.1,
          hy.2.trans (Finset.mem_Icc.1 (hhW k₁)).2⟩
        refine ⟨o.symm ⟨y, hyW⟩, ?_, by simp⟩
        rw [Finset.mem_coe, Finset.mem_Icc, ho, ho']
        simpa using hy
      rw [Fin.card_Icc] at h1 h2
      have h3 : (k₁ : ℕ) ≤ k₂ := hk
      omega)
  have hpos : ∀ k, 0 ≤ f k := fun k => le_trans (by positivity) (hflh k).1
  have hlt : ∀ k, (f k).toNat < W.card := fun k => by
    have := (hflh k).2
    have := (h' k).2
    omega
  refine ⟨fun k => (o ⟨(f k).toNat, hlt k⟩).1, fun k₁ k₂ hk => ?_, fun k => ?_⟩
  · have h1 := congrArg Fin.val (o.injective (Subtype.ext hk))
    simp only at h1
    have := hpos k₁
    have := hpos k₂
    exact hf.injective (by omega)
  · rw [Finset.mem_Icc, ← ho, ← ho', Fin.le_def, Fin.le_def]
    have := hflh k
    have := hpos k
    simp only at this ⊢
    omega

end LatticeDisk
