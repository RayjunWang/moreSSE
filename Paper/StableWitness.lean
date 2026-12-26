import Paper.StableInsert

/-! # Recording an input pair with its word condition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
open Matrix Williams.PositiveDelay WilliamsSSE.Filtered Corner
variable {J K Z : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [PartialOrder Z] {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l : J → Z} {r : K → Z}
  {a : Linear.Frame A l q} {b : Linear.Frame D r q}
  {X : Matrix J K ℤ} {Y : Matrix K J ℤ}

theorem witness (a : Linear.Frame A l q) (b : Linear.Frame D r q)
    (u : Linear.Pair A D l r q X Y k) (v : Good X) (w : Good Y) :
    ∃ U V, Cross (port a b) (Filtered.fst A D l r) (Filtered.snd A D l r) U V k ∧
      Good U.val ∧ Good V.val ∧ U.val.toBlocks₁₂=X := by
  obtain ⟨U,V,t,i,j⟩ := insert_pair a b u
  refine ⟨U,V,t,?_,?_,by simp [i]⟩
  · rw [i]
    rintro (i|i) (j|j) <;> simp
    exact v i j
  · rw [j]
    rintro (i|i) (j|j) <;> simp
    exact w i j

theorem lift_source [Algebra ℚ E] {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ}
    {U : blocks A D l r}
    (u : Reads ψ (port a b) n x (port a b^n*U))
    (v : U.val.toBlocks₁₂=X) (w : Linear.Lifts A D X) : WordLift a b ψ x := by
  refine ⟨n,_,u,?_⟩
  rw [(source_later a b U n).2,v,Linear.postpone]
  exact w

end WilliamsSSE.Paper.StableOrder
end
