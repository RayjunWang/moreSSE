import Paper.PrivateRemove

/-! # Simultaneous numbering of two path lengths, including empty graphs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E}

structure Names (G : Weighted V E) (n : ℕ) where
  left : G.Trace n ↪ ℕ
  right : G.Trace (n+1) ↪ ℕ
  apart : ∀ x y, left x ≠ right y
  word : ℕ → ℕ → G.Node
  len : ℕ → ℕ
  read_left : ∀ x, word (left x) = G.view x
  read_right : ∀ y, word (right y) = G.view y
  len_left : ∀ x, len (left x) = n+1
  len_right : ∀ y, len (right y) = n+1+1

theorem names [Fintype V] [Fintype E] (G : Weighted V E) (n : ℕ) :
    Nonempty (Names G n) := by
  let T := Option (G.Trace n ⊕ G.Trace (n+1))
  let key : T ↪ ℕ :=
    (Fintype.equivFin T).toEmbedding.trans ⟨Fin.val,Fin.val_injective⟩
  let L : G.Trace n ↪ ℕ :=
    ⟨fun x => key (some (.inl x)),fun _ _ h => Sum.inl.inj (Option.some.inj (key.injective h))⟩
  let R : G.Trace (n+1) ↪ ℕ :=
    ⟨fun x => key (some (.inr x)),fun _ _ h => Sum.inr.inj (Option.some.inj (key.injective h))⟩
  let get : ℕ → T := Function.invFun key
  have l (x) : get (L x) = some (.inl x) := Function.leftInverse_invFun key.injective _
  have r (x) : get (R x) = some (.inr x) := Function.leftInverse_invFun key.injective _
  let w : T → ℕ → G.Node :=
    fun t => Option.elim t (fun _ => .inl none) (Sum.elim G.view G.view)
  let a : T → ℕ := fun t => Option.elim t 0 (Sum.elim (fun _ => n+1) (fun _ => n+1+1))
  refine ⟨⟨L,R,?_,w ∘ get,a ∘ get,?_,?_,?_,?_⟩⟩
  · intro x y e
    have h := l x
    rw [e,r] at h
    cases h
  · intro x
    rw [Function.comp_apply,l]
    rfl
  · intro y
    rw [Function.comp_apply,r]
    rfl
  · intro x
    rw [Function.comp_apply,l]
    rfl
  intro y
  rw [Function.comp_apply,r]
  rfl

end WilliamsSSE.Paper.Subdivision
end
