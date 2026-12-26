import Paper.WindowCount

/-! # Both products of the alternating windows -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Windows
open Williams Williams.Restriction Williams.Restriction.Windows
open scoped Classical

variable {α : Type} {ok : α → α → Prop} {start finish : α → Prop}
  {word : ℕ → ℕ → α} {D U E V : List ℕ} {m n s H d i j : ℕ}

variable {β : Type} [CommRing β]

theorem Pair.forward (p : Pair ok start finish s n m H)
    (len : s+1 < n) (total : m+s=n+1)
    (phase : ∀ i ∈ p.D ++ p.U, finish (p.word i s)) (t : β) :
    Agree (jump (p.graph.matrix t) (p.E ++ p.V)) (adjacency t n (s+1) p.word)
      (p.D ++ p.U) := by
  intro i hi j hj
  have a := p.spec.alternates
  rw [Network.jump_two t (show 0+1=1 by decide) a.out a.back i hi j hj,Network.two]
  have nd := (List.nodup_append'.mp p.unique).2.1
  rw [count_middle p.right nd (p.left.valid i hi) (p.left.valid j hj) (phase i hi)
    len total _ _ (fun _ h => left_entry p hi h) (fun _ h => right_entry p h hj)]
  unfold adjacency
  split <;> simp

theorem Pair.backward (p : Pair ok start finish s n m H)
    (len : 1+s < m) (total : m+s=n+1)
    (phase : ∀ i ∈ p.E ++ p.V, start (p.word i 1)) (t : β) :
    Agree (jump (p.graph.matrix t) (p.D ++ p.U)) (adjacency t m (1+s) p.word)
      (p.E ++ p.V) := by
  intro i hi j hj
  have a := p.spec.alternates
  rw [Network.jump_two t (show 1+0=1 by decide) a.back a.out i hi j hj,Network.two]
  have nd := (List.nodup_append'.mp p.unique).1
  rw [count_middle p.left nd (p.right.valid i hi) (p.right.valid j hj) (phase i hi)
    len total.symm _ _ (fun _ h => right_entry p hi h) (fun _ h => left_entry p h hj)]
  unfold adjacency
  split <;> simp

end WilliamsSSE.Paper.Windows
end
