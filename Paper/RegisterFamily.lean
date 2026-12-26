import Paper.RegisterAnchor

/-! # The chosen lifts and the small integral samples suffice -/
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

variable {I : Ideal E} [I.IsTwoSided]

theorem pick_set (u : Reduction Λ Ω π z h)
    (O : Object Λ z e) (i : Forms.Integral Ω.toAddSubgroup b)
    (j : ∀ v, L v ∈ Λ) (t' : ∀ v, π (L v)=b v) (p : Input Ω (π z) b d r')
    (y : BasisSize Ω b (π e) c N)
    (eq : M = Local.total n (Forms.limit t n r') d (Forms.cap n N))
    (hm : Forms.Fits M a) (ht : Forms.Fits d a)
    (n₀ : Forms.Integral Λ.toAddSubgroup o) (m : Forms.ProductBound o r)
    (ii : ∀ x, x ∈ I ↔ π x=0) (nil : I^h=⊥) (g : Cover Λ o H I) (l : limited o B e) :
    ∃ T : Set (Loop O), All T ∧
      (∀ v ∈ T, Cleared Λ z (2*h*time t n M a) v.val.forward v.val.back) ∧
      ∀ v ∈ T, v ∈ samples O o I (cap s r B H h) ∨
        (Built π b L (time t n M a) v.val ∧
        (u.down v.val).matrix c c ∈ labelsAt (Local.coeff b (π z)) d (Address.addr M (model b c))) := by
  let Z := model b c
  let A := labelsAt (Local.coeff b (π z)) d (Address.addr M Z)
  let O' : Object Ω (π z) (π e) := ⟨p.central,u.maps _ O.mem,by rw [← map_mul,O.idemp]⟩
  have l₀ : Forms.cap n N ≤ M := by rw [eq];unfold Local.total Local.width Local.envelope;omega
  have b₀ := Local.vertex l₀ y.action
  let k := time t n M a
  let S := samples O o I (cap s r B H h)
  let T := {v : Loop O | Cleared Λ z (2*h*k) v.val.forward v.val.back ∧
    (v ∈ S ∨ Built π b L k v.val ∧ (u.down v.val).matrix c c ∈ A)}
  refine ⟨T,?_,fun _ a => a.1,fun _ a => a.2⟩
  have incl : S ⊆ T := fun _ t =>
    ⟨(kernel_sample u (fun x => (ii x).mp) t).1.mono u.mem (Nat.zero_le _),Or.inl t⟩
  intro G _ _ σ v₀
  refine cover_all n₀ u ii nil (universal u (fun x => (ii x).mp) n₀ m g O l)
    incl (projection O' c) (faithful ..) (D:=A) ?_ ?_ σ v₀
  · intro v
    have q := v.val.iso y.toData y.toData p.integral p.central
    have w := (Local.cleared (p.captured y.toData) y.action y.action).mp q
    rw [← eq] at w
    exact captures_loop p.size w
  intro x t₀
  obtain ⟨Q,j₀,t₁,w⟩ := traceLabel p.size t₀
  rw [Address.tuple_addr b₀] at w
  rw [Address.count_vertices] at t₁
  obtain ⟨v,r₀,_,q⟩ := reading y y p.integral p.central hm ht b₀ w t₁
  obtain ⟨v',f,z₀,h₀⟩ := pick_lift u O O i j t' v q
  have r₁ : (u.down v').matrix c c=x := by rw [f,r₀]
  exact ⟨⟨v'⟩,⟨z₀,Or.inr ⟨h₀,r₁.symm ▸ t₀⟩⟩,r₁⟩

end WilliamsSSE.Paper.Machine
end
