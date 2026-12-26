import Paper.LocalWalk
import Paper.RouteCompress

/-! # Preserving the finite image while shortening the path in the quotient order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}
open WilliamsSSE.Paper.Pivot
variable {a b t k m : ℕ} {A B : Forms.Square n}
variable {G C : Type} [Group G] [Group C] [Finite C] {π : G →* Mat n} {σ : G →* C}

def budget (v c : ℕ) := v+c*(2*v+1)

theorem short (u : Forms.Fits N t) (v : Forms.Fits d t)
    (x : Vertex N X) (y : Vertex N Y)
    (h : route (links w d n N) X Y = some (P,Q))
    (l : ∀ a ∈ generators (links w d n N) Y, ∃ v, π v=a)
    (σ : G →* C) {z : G} {R : Mat n} (p : Travel w d N Y Y (π z) R) :
    ∃ j, σ j = σ z ∧ ∃ m ≤ budget (tuples s n N).length (Nat.card C),
      ∃ f : (Mat n)ˣ, (f:Mat n)=P*π j ∧ Frames.Through t m (uniform X) (uniform Y) f := by
  obtain ⟨i,a,r⟩ := Routes.length h
  obtain ⟨j,⟨b,k,q,f⟩,e⟩ := Routes.compressed (reversible ..) l σ ⟨R,trail p⟩
  obtain ⟨_,g,t,_,u⟩ := walk u v x (r.join f)
  have ai := a.trans (depth_bound w d x)
  have ak := q.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (depth_bound w d y)) _))
  exact ⟨j,e,i+k,Nat.add_le_add ai ak,g,t,u⟩

omit [Group C] [Finite C] in
theorem estimate (u : Forms.Fits N t) (s n : ℕ) (c : Forms.Fits (Nat.card C) k) :
    Forms.Fits (budget (tuples s n N).length (Nat.card C))
      (tupleBits s n t + (k+(1+tupleBits s n t+0+1))+1) := by
  have p := tuple_bound_bits s n u
  exact p.add (c.mul ((twoBit.mul p).add oneBit))

end WilliamsSSE.Paper.Local
end
