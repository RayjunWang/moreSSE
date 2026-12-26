import Paper.RegisterPackedProduct

/-! # Certificates selected by cases -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Filter
variable {m l : X → ℕ} {r s : X → ℤ}
  {A B : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {C : ∀ x, Matrix (Fin (n x)) (Fin (l x)) ℤ}
variable {P : X → Prop}

theorem Badge.test (Γ : View X) (P : X → Prop) : ∀ᶠ c : Badge Γ in atTop, Test c.view P :=
  available Γ ((Small.const 1).mono fun _ => bit_le _)

theorem Badge.sub (k : Badge (Γ.sub P)) :
    ∀ᶠ c : Badge Γ in atTop, Can (c.view.sub P) k.code := by
  classical
  let f (x : X) := if h : P x then k.code ⟨x,h⟩ else 0
  have t : Small Γ.size f := by
    obtain ⟨p,s⟩ := k.small
    refine ⟨p,fun x => ?_⟩
    unfold f
    split
    · rename_i h
      exact s ⟨x,h⟩
    · exact Nat.zero_le _
  filter_upwards [available Γ t] with c u
  exact (u.pull (Query.incl _ P)).congr fun y => dif_pos y.property

def Badge.fromSub {k : Badge (Γ.sub P)} {c : Badge Γ} (t : Can (c.view.sub P) k.code) :
    Query (c.view.sub P) k.view :=
  ⟨id,fun _ => rfl,t,0,fun _ => rfl⟩

theorem Brief.split (P : X → Prop)
    (p : Brief (Γ.sub P) (fun x => r x)) (q : Brief (Γ.sub fun x => ¬ P x) (fun x => r x)) :
    Brief Γ r := by
  obtain ⟨b,t⟩ := Filter.Eventually.exists p
  obtain ⟨d,u⟩ := Filter.Eventually.exists q
  unfold Brief
  filter_upwards [Badge.test Γ P,b.sub,d.sub] with c v w z
  exact Signed.branch v (t.pull (Badge.fromSub w)) (u.pull (Badge.fromSub z))

theorem Compact.split (P : X → Prop)
    (p : Compact (Γ.sub P) (fun x => A x)) (q : Compact (Γ.sub fun x => ¬ P x) (fun x => A x)) :
    Compact Γ A := by
  obtain ⟨b,t⟩ := Filter.Eventually.exists p
  obtain ⟨d,u⟩ := Filter.Eventually.exists q
  unfold Compact
  filter_upwards [Badge.test Γ P,b.sub,d.sub] with c v w z
  exact Entries.branch v (t.pull (Badge.fromSub w)) (u.pull (Badge.fromSub z))

end WilliamsSSE.Paper.Machine
end
