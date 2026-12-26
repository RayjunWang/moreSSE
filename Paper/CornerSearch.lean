import Paper.CornerLoops
import Paper.AddressResources
import Paper.AddressScratch

/-! # Isomorphism and generation in a localized semisimple order by the bounded graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {O : Object Λ z e}

variable {r : ℕ}

structure Input (Λ : Subring E) (z : E) (o : Basis (Fin s) ℚ E) (d r : ℕ) : Prop where
  perfect : WilliamsSSE.Order.Perfect E
  integral : z ∈ Λ
  central : ∀ y, Commute z y
  size : 0 < d
  product : Forms.ProductBound o r
  scalar : ∃ k : ℕ, ∃ t ∈ Λ, z*t=((d^k:ℕ):ℚ) • (1:E)

theorem Input.captured (p : Input Λ z o d r) (u : Data Λ o e b) :
    Local.Captured (Local.coeff o z) d (Forms.limit s n r) (model o b) := by
  obtain ⟨k,t,h,a⟩ := p.scalar
  intro Y H i j
  exact Local.localized p.perfect u.order p.product p.integral h p.central p.size a
    (rep e) u.represents i j

theorem decide (p : Input Λ z o d r) (u : Data Λ o e b) (v : Data Λ o f c) :
    Address.choose (Address.reduce d (Local.coeff o z)) d r (model o c) (model o b) = true ↔
      Nonempty (Pair Λ z e f) := by
  have t := Address.recognizes (Y:=model o b) (p.captured v)
  simp only [Address.choose] at t
  simp only [Address.choose,Address.graph_reduce]
  rw [t]
  constructor
  · rintro ⟨A,B,h⟩
    obtain ⟨q,_⟩ := (exact_pair u v p.integral p.central).mp h
    exact ⟨q⟩
  rintro ⟨q⟩
  exact ⟨_,_,q.iso u v p.integral p.central⟩

theorem generates (p : Input Λ z o d r) (u : Data Λ o e b) (O : Object Λ z e)
    (A : Local.Mat n) :
    A ∈ Submonoid.closure {B | B ∈ Local.generateAut (Local.coeff o z) d r (model o b)} ↔
      ∃ g, projection O b g = A :=
  (Local.automorphisms (p.captured u)).trans ((projects O u p.integral) A).symm

end WilliamsSSE.Paper.Corner
end
