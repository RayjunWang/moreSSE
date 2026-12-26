import Paper.RegisterWalkRead

/-! # Closing an arbitrary edge with two consistently chosen paths -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Address (Label Node tuple matrix)
open Forms (rational)
variable {s n N d : ℕ} {w : Option (Fin s) → ℤ} {u v : Node s n N}
open Address (vertices)
open Routes
variable {o : Node s n N} {t : Ticket n N}
  {B C : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}

def Reached (w : Option (Fin s) → ℤ) (d : ℕ) (o v : Node s n N) :=
  Relation.ReflTransGen (localStep w d n N) o v

def loopLabel (w : Option (Fin s) → ℤ) (d : ℕ) (o u v : Node s n N) (t : Ticket n N) :=
  outLabel w d o u * Ticket.go t d * inLabel w d o v

def labelsAt (w : Option (Fin s) → ℤ) (d : ℕ) (o : Node s n N) : Set (Local.Mat n) :=
  {M | ∃ u v t, Reached w d o u ∧ Reached w d o v ∧ Ticket.ok t w d u v ∧
    M=loopLabel w d o u v t}

theorem traceLabel (p : 0<d) (h : P ∈ labelsAt w d o) :
    ∃ Q k, k ≤ 2*vertices s n N+1 ∧
      Walk (Local.links w d n N) k (tuple o) (tuple o) P Q := by
  obtain ⟨u,v,t,r,y,a,rfl⟩ := h
  obtain ⟨i,l,b⟩ := rooted_walk p r
  obtain ⟨j,m,c⟩ := rooted_walk p y
  have e : Walk (Local.links w d n N) 1 (tuple u) (tuple v) (Ticket.go t d)
      (Ticket.back t d) := .atom (e:=⟨_,_,_,_⟩) (Local.links_mem.mpr (Ticket.adj a))
  exact ⟨_,i+1+j,by omega,(b.join e).join (c.flip (Local.reversible ..))⟩

theorem inner_cancel (p : 0<d) (a : Reached w d o v) :
    inLabel w d o v * outLabel w d o v = 1 := by
  obtain ⟨_,_,b⟩ := rooted_walk p a
  exact (b.flip (Local.reversible ..)).trail.cancel (Local.reversible ..)

theorem collapse {M : Type} [Monoid M] {a b : M} (h : b*a=1) (X P Q Y : M) :
    X*P*b*(a*Q*Y)=X*(P*Q)*Y := by
  rw [← mul_assoc,← mul_assoc, mul_assoc (X*P),h,mul_one,mul_assoc X P Q]

theorem reach_after (h : Local.Travel w d N B C P Q)
    (r : Reached w d o (Address.addr N B)) : Reached w d o (Address.addr N C) :=
  Relation.ReflTransGen.trans r (Address.lift h)

end WilliamsSSE.Paper.Machine
end
