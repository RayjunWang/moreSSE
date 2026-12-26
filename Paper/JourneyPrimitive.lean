import Paper.JourneyDecision

/-! # The primitive prescribed-map problem is in polynomial space -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
variable {m l k q u η : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {U : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {V : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ}
namespace Journey
variable {r s i j t : X → ℕ}
  {H : ∀ x, Board (r x)} {K : ∀ x, Board (s x)}
  {P : ∀ x, Pivot.Z (m x) (r x)} {Q : ∀ x, Pivot.Z (r x) (m x)}
  {R : ∀ x, Pivot.Z (n x) (s x)} {S : ∀ x, Pivot.Z (s x) (n x)}
  {α β γ δ : ∀ x, SG.Vector (Prescription.compareLevel (m x))}

theorem specified (a : Data Γ A η) (b : Data Γ B η) (u : Entries Γ U)
    (w : ∀ x, Prescription.Admissible (A x) (B x) (U x)) :
    ∃ l : X → ℕ, ∃ V : ∀ x, Pivot.Z (n x) (m x), Can Γ l ∧ (∀ x, 0<l x) ∧
      ∀ x, PositiveDelay.Signed (ints (A x)) (ints (B x)) (U x) (V x) (l x) := by
  obtain ⟨t,c,d⟩ := u.width a.order b.order
  have f (x : X) : Pivot.Small (η x) (ints (A x)) := by
    intro i j
    rw [ints_apply,Int.natAbs_natCast]
    exact a.bound x i j
  have g (x : X) : Pivot.Small (η x) (ints (B x)) := by
    intro i j
    rw [ints_apply,Int.natAbs_natCast]
    exact b.bound x i j
  choose V v _ using fun x => Stationary.specified_inverse (t:=t x) (f x) (g x)
    (fun i j => (d x i j).le) (w x).stationary
  exact ⟨_,_,lag_bound a.order b.order c,fun _ => by unfold PosLag.lag PosLag.right;omega,v⟩

theorem primitive : PrimitiveTest := by
  intro X Γ m n η A B U y a b u p q w
  have im (x : X) : 0<m x := Fin.pos_iff_nonempty.mpr (p x).1
  have jn (x : X) : 0<n x := Fin.pos_iff_nonempty.mpr (q x).1
  have c := cutoff_access a.order a.dim im
  have v : Qty Γ (fun x => Prescription.compareLevel (m x)) := ⟨c.1,c.2⟩
  obtain ⟨l,V,g,d,e⟩ := specified a b u w
  obtain ⟨s,f⟩ := pick_regular a im
  obtain ⟨t,h⟩ := pick_regular b jn
  obtain ⟨P,Q,α,β,_,r₁,z₁,_,k₁⟩ := s.trip v
  obtain ⟨R,S,γ,δ,r₂,_,_,z₂,k₂⟩ := t.trip v
  have de := s.read.detRegister s.size.can s.size.short y
    (a.dim.add (s.width.short.add s.width.short)) s.height
  have time := (((s.time.add (.lit 1)).add g).add (t.time.add (.lit 1)))
  exact from_trips a b u p q w v e d k₁ k₂ f h s.size time de s.read r₁ r₂ z₁ z₂

theorem prescribed : Prescribed := prescribed_of_primitive primitive

end Journey

end WilliamsSSE.Paper.Machine
end
