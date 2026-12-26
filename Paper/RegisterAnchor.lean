import Paper.RegisterPicked

/-! # A readable starting path between the two corners -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Module Corner
open WilliamsSSE.Order (part)
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {π : E →+* F} {z e f : E}
  {s t n d h k m r r' a N M H B : ℕ}
  {o : Basis (Fin s) ℚ E} {b : Basis (Fin t) ℚ F}
  {L : Fin t → E}
  {c : Basis (Fin n) ℚ (part (π e))} {l : Basis (Fin n) ℚ (part (π f))}

theorem pick_seed (u : Reduction Λ Ω π z h)
    (O : Object Λ z e) (W : Object Λ z f) (i : Forms.Integral Ω.toAddSubgroup b)
    (j : ∀ v, L v ∈ Λ) (t' : ∀ v, π (L v)=b v) (p : Input Ω (π z) b d r')
    (y : BasisSize Ω b (π e) c N) (v : BasisSize Ω b (π f) l N)
    (eq : M = Local.total n (Forms.limit t n r') d (Forms.cap n N))
    (hm : Forms.Fits M a) (ht : Forms.Fits d a) (x : Pair Λ z e f) :
    ∃ g : Pair Λ z e f,
      Cleared Λ z (2*h*time t n M a) g.forward g.back ∧
      Built π b L (time t n M a) g ∧
      (u.down g).matrix c l = outLabel (Local.coeff b (π z)) d
        (Address.addr M (model b l)) (Address.addr M (model b c)) := by
  have f₀ : Forms.cap n N ≤ M := by rw [eq];unfold Local.total Local.width Local.envelope;omega
  have m := Local.vertex f₀ v.action
  have e := Local.vertex f₀ y.action
  have q := (u.down x).iso y.toData v.toData p.integral p.central
  have w := (Local.cleared (p.captured v.toData) v.action y.action).mp q
  rw [← eq] at w
  obtain ⟨k,d₀,w⟩ := realizes_all p.size w m e
  have v₀ : k ≤ letters t n M := by
    rw [Address.count_vertices] at d₀
    unfold letters
    omega
  obtain ⟨g,r,_,q⟩ := reading y v p.integral p.central hm ht m w v₀
  obtain ⟨g',i,v',l⟩ := pick_lift u O W i j t' g q
  exact ⟨g',v',l,by rw [i,r]⟩

end WilliamsSSE.Paper.Machine
end
