import Paper.NamedSettings

/-! # Closing a finite set under differences by an explicit iteration -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
variable {L : Type} [AddCommGroup L] [Fintype L] [DecidableEq L]

def grow (s : Finset L) := Finset.univ.filter fun x =>
  x ∈ s ∨ ∃ u ∈ s, ∃ v ∈ s, u-v=x

theorem grow_iff {s : Finset L} {x : L} :
    x ∈ grow s ↔ x ∈ s ∨ ∃ u ∈ s, ∃ v ∈ s, u-v=x := by
  simp only [grow,Finset.mem_filter,Finset.mem_univ,true_and]

theorem grows (s : Finset L) : s ⊆ grow s := fun _ h => grow_iff.mpr (.inl h)

def level (s : Finset L) : ℕ → Finset L
  | 0 => insert 0 s
  | n+1 => grow (level s n)

theorem starts (s : Finset L) (n : ℕ) {x : L} (h : x=0 ∨ x ∈ s) : x ∈ level s n := by
  induction n with
  | zero => exact Finset.mem_insert.mpr h
  | succ _ ih => exact grows _ ih

theorem steps (s : Finset L) (n : ℕ) :
    grow (level s n)=level s n ∨ n < (level s n).card := by
  induction n with
  | zero => exact Or.inr (Finset.card_pos.mpr ⟨_,starts s 0 (Or.inl rfl)⟩)
  | succ n ih =>
    rcases ih with g|g
    · exact Or.inl (congrArg grow g)
    by_cases t : level s n=level s (n+1)
    · exact Or.inl (congrArg grow t.symm)
    have h : level s n ⊂ level s (n+1) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨grows _,t⟩
    exact Or.inr (lt_of_le_of_lt g (Finset.card_lt_card h))

def close (s : Finset L) := level s (Fintype.card L)

theorem fixed (s : Finset L) : grow (close s)=close s :=
  (steps s (Fintype.card L)).resolve_right (not_lt_of_ge (Finset.card_le_univ _))

end WilliamsSSE.Paper.Named
end
