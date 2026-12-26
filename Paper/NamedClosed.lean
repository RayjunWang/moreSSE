import Paper.NamedSubgroups

/-! # The finite iteration computes the least subgroup containing the input -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
variable {L : Type} [AddCommGroup L] [Fintype L] [DecidableEq L]

theorem zero (s : Finset L) : 0 ∈ close s := starts _ _ (Or.inl rfl)

theorem diff {s : Finset L} {u v : L} (h : u ∈ close s) (g : v ∈ close s) :
    u-v ∈ close s := by
  rw [← fixed]
  exact grow_iff.mpr (.inr ⟨_,h,_,g,rfl⟩)

def generated (s : Finset L) : AddSubgroup L where
  carrier := {x | x ∈ close s}
  zero_mem' := zero _
  neg_mem' := by
    intro x hx
    simpa using diff (zero s) hx
  add_mem' := by
    intro x y hx hy
    have h : x-(0-y) ∈ close s := diff hx (diff (zero s) hy)
    simpa using h

theorem initial {s : Finset L} {x : L} (h : x ∈ s) : x ∈ generated s :=
  starts _ _ (Or.inr h)

theorem least {s : Finset L} {G : AddSubgroup L} (p : ∀ x ∈ s, x ∈ G) : generated s ≤ G := by
  have t (n : ℕ) : ∀ x ∈ level s n, x ∈ G := by
    induction n with
    | zero =>
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl|h
      · exact G.zero_mem
      exact p _ h
    | succ n ih =>
      intro x hx
      rcases grow_iff.mp hx with f|⟨u,h,v,g,rfl⟩
      · exact ih x f
      exact G.sub_mem (ih u h) (ih v g)
  exact fun x hx => t _ x hx

end WilliamsSSE.Paper.Named
end
