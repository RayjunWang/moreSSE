import Paper.CornerFrame

/-! # Phase signs transfer to right multiplication matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s m k ℓ N r : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {u v : (Local.Mat n)ˣ}
variable {S : Type} [AddCommGroup S] {τ σ : E → S}

structure Colors (e f : E) (σ τ : E → S) : Prop where
  twice : ∀ a : S, a+a=0
  loop : ∀ p q : Fraction e e, σ (q.forward*p.forward)=σ p.forward+σ q.forward
  move : ∀ (p : Fraction e f) (q : Fraction e e),
    τ (q.forward*p.forward)=τ p.forward+σ q.forward

theorem read_product (a : e*e=e) (p : Fraction e f) (q : Fraction e e)
    (r : p.matrix b c=(u:Local.Mat n)) (t : q.matrix b b=(v:Local.Mat n)) :
    readFrame a b c ↑(u*v)=q.forward*p.forward := by
  rw [Units.val_mul,← r,← t,Pair.matrix,Pair.matrix,multiply,read_array]

def loopRead (a : Data Λ o e b) (σ : E → S) (w : Frames.Aut (vertex o b)) :=
  σ (readFrame a.fixed b b ↑(Frames.val (vertex o b) w))

def endRead (a : Data Λ o e b) (c : Basis (Fin n) ℚ (part f)) (τ : E → S)
    (w : (Local.Mat n)ˣ) := τ (readFrame a.fixed b c ↑w)

theorem Colors.signs (a : Data Λ o e b) (h : Colors e f σ τ) :
    Frames.Signs (loopRead a σ) := by
  refine ⟨?_,h.twice⟩
  intro x y
  obtain ⟨p,l,_⟩ := recover_frame a a (u:=Frames.val _ x) x.property
  obtain ⟨q,r,_⟩ := recover_frame a a (u:=Frames.val _ y) y.property
  unfold loopRead
  rw [map_mul,read_product a.fixed p q l r,read_pair a.fixed p l,read_pair a.fixed q r]
  exact h.loop p q

theorem Colors.change (a : Data Λ o e b) (d : Data Λ o f c) (h : Colors e f σ τ)
    (u : (Local.Mat n)ˣ) (z : Frames.Acts (vertex o c) (vertex o b) u)
    (v : Frames.Aut (vertex o b)) :
    endRead a c τ (u * Frames.val _ v) = endRead a c τ u + loopRead a σ v := by
  obtain ⟨p,l,_⟩ := recover_frame a d z
  obtain ⟨q,r,_⟩ := recover_frame a a (u:=Frames.val _ v) v.property
  unfold endRead loopRead
  rw [read_product a.fixed p q l r,read_pair a.fixed p l,read_pair a.fixed q r]
  exact h.move p q

end WilliamsSSE.Paper.Corner
end
