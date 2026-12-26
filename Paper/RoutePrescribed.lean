import Paper.LocalImage
import Paper.RouteLetters

/-! # A finite image realized by a short word in the chosen lifts -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}
open WilliamsSSE.Paper.Pivot
variable {a b t k m : ℕ} {A B : Forms.Square n}
variable {G C : Type} [Group G] [Group C] [Finite C] {π : G →* Mat n} {σ : G →* C}

variable {T : Set G} {a₀ : C}

theorem prescribed (u : Forms.Fits N t) (v : Forms.Fits d t)
    (x : Vertex N X) (y : Vertex N Y)
    (q : route (links w d n N) X Y = some (P,Q))
    (h : ∀ j ∈ T, π j = 1 ∨ π j ∈ generators (links w d n N) Y)
    (p : a₀ ∈ Submonoid.closure (σ '' T)) :
    ∃ l : List G, (∀ j ∈ l, j ∈ T) ∧ l.length < Nat.card C ∧ σ l.prod = a₀ ∧
      ∃ m ≤ budget (tuples s n N).length (Nat.card C),
        ∃ f : (Mat n)ˣ, (f:Mat n)=P*π l.prod ∧ Frames.Through t m (uniform X) (uniform Y) f := by
  let r := (tuples s n N).length
  have c (j : G) (e : j ∈ T) : Cost (links w d n N) Y (2*r+1) (π j) := by
    rcases h _ e with i | i
    · rw [i];exact .one ..
    exact Cost.mono (Routes.closed (reversible ..) i)
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (depth_bound _ _ y)) _)
  obtain ⟨l,k,b,e⟩ := Routes.letters_short p
  obtain ⟨i,a,g⟩ := Routes.length q
  obtain ⟨R,j,d,f⟩ := Routes.word_cost c k
  obtain ⟨_,F,z,_,t⟩ := walk u v x (g.join f)
  exact ⟨l,k,b,e,i+j,Nat.add_le_add (a.trans (depth_bound _ _ x))
      (d.trans (Nat.mul_le_mul_right _ b.le)),F,z,t⟩

end WilliamsSSE.Paper.Local
end
