import Paper.ComparisonSwitch
import Paper.SignedVector

/-! # A signed cost for the interchange, with its delay left implicit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {q k n m l N : ℕ} {A : Matrix (Fin n) (Fin n) ℕ}
  {X Y Z U V W : Matrix (Fin n) (Fin n) ℤ} {a b : SG.Vector N}

def Price (A : Matrix (Fin n) (Fin n) ℕ) (X : Matrix (Fin n) (Fin n) ℤ) (a : SG.Vector N) :=
  ∃ i, Chain (SG.rule N) (ints A) (ints A) (ints A^i*X) a

theorem Move.price (h : Move A q X) (N : ℕ) : ∃ a : SG.Vector N, Price A X a := by
  obtain ⟨_,_,p,_⟩ := h.lag
  obtain ⟨i,a,v⟩ := Signed.integral (SG.rule N) p.forward p.first p.second
  exact ⟨a,i,v⟩

theorem Price.prepend (h : Price A X a) (t : Price A Y b) (p : Move A q X) :
    Price A (X*Y) (a+b) := by
  obtain ⟨i,v⟩ := h
  obtain ⟨j,w⟩ := t
  exact ⟨i+j,by rw [Stationary.raise_product p.comm];exact v.join w⟩

theorem Price.power (h : Price A (ints A^k) a) : a ∈ SG.group A N := by
  obtain ⟨i,v⟩ := h
  rw [← pow_add] at v
  rw [Signed.unique v (Stationary.time_power _ _ _)]
  exact (SG.group A N).nsmul_mem (Stationary.time_allowed A N) _

theorem Price.lifts (ha : PrimitiveGraph A) (w : Admissible A A Z)
    {a : SG.Vector (Prescription.compareLevel n)}
    (h : Price A Z a) (u : a ∈ SG.group A _) : Lifts A A Z := by
  obtain ⟨i,h⟩ := h
  exact (postpone i).mp ((Prescription.primitive_test ha ha (w.later i) h).mpr u)

theorem Switch.zero (h : Switch A q Z) (N : ℕ) :
    ∃ a : SG.Vector N, Price A Z a ∧ a ∈ SG.group A N := by
  obtain ⟨W,X,Y,V,l,w,x,y,v,t,rfl⟩ := h
  obtain ⟨b,p⟩ := w.price N
  obtain ⟨c,u⟩ := x.price N
  obtain ⟨d,r⟩ := y.price N
  obtain ⟨e,z⟩ := v.price N
  have u₁ := p.prepend (u.prepend (r.prepend z y) x) w
  have u₂ := p.prepend (r.prepend (u.prepend z x) y) w
  rw [← Matrix.mul_assoc X,← Matrix.mul_assoc,← Matrix.mul_assoc] at u₁
  rw [← Matrix.mul_assoc Y,← Matrix.mul_assoc,← Matrix.mul_assoc,t,
    add_left_comm d c e] at u₂
  exact ⟨_,u₁,u₂.power⟩

end WilliamsSSE.Paper.Comparison
end
