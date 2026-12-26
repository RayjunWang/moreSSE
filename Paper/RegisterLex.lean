import Paper.RegisterSigns

/-! # Lexicographic comparisons on short tuples -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}
open Orders Patterns
variable {i j : ∀ x, Fin (d x)}

structure Compare (Γ : View X) {I : X → Type} [∀ x, LinearOrder (I x)]
    (g h : ∀ x, I x) : Prop where
  eq : Test Γ (fun x => g x=h x)
  lt : Test Γ (fun x => g x<h x)

theorem Can.cmp (p : Can Γ a) (q : Can Γ b) : Compare Γ a b :=
  ⟨p.eq q,p.lt q⟩

theorem Index.cmp (p : Index Γ i) (q : Index Γ j) : Compare Γ i j :=
  ⟨p.eq q,p.lt q⟩

theorem Compare.pair [∀ x, LinearOrder (I x)] [∀ x, LinearOrder (J x)]
    {a b : ∀ x, I x} {c e : ∀ x, J x}
    (p : Compare Γ a b) (q : Compare Γ c e) :
    Compare Γ (fun x => toLex (a x,c x)) (fun x => toLex (b x,e x)) :=
  ⟨(p.eq.and q.eq).congr fun _ => by simp,
    (p.lt.or (p.eq.and q.lt)).congr fun _ => by rw [Prod.Lex.toLex_lt_toLex]⟩

def TokenRead (Γ : View X) {m n : X → ℕ} (t : ∀ x, Token (m x) (n x)) :=
  ∃ (a b : ∀ x, Fin (m x)) (c : ∀ x, Fin (n x)) (i j : X → ℕ),
    Index Γ a ∧ Index Γ b ∧ Index Γ c ∧ Can Γ i ∧ Can Γ j ∧
    ∀ x, t x=token (a x) (b x) (c x) (i x) (j x)

variable {f g : ∀ x, Token (m x) (n x)}

theorem TokenRead.cmp (p : TokenRead Γ f) (q : TokenRead Γ g) : Compare Γ f g := by
  obtain ⟨_,_,_,_,_,a,b,c,i,j,u⟩ := p
  obtain ⟨_,_,_,_,_,x,y,z,k,l,v⟩ := q
  rw [funext u,funext v]
  exact (a.cmp x).pair ((b.cmp y).pair ((c.cmp z).pair ((i.cmp k).pair (j.cmp l))))

theorem TokenRead.pull (p : TokenRead Γ f) (v : Query Δ Γ) :
    TokenRead Δ (fun y => f (v y)) := by
  obtain ⟨_,_,_,_,_,a,b,c,i,j,u⟩ := p
  exact ⟨_,_,_,_,_,a.pull v,b.pull v,c.pull v,i.pull v,j.pull v,fun _ => u _⟩

end WilliamsSSE.Paper.Machine
end
