import Paper.CheckMatch

/-! # Two succinct matrices and a scalar as a single certificate -/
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
open Filter

variable {P : X → Prop}

theorem discharge (y : Can Γ Γ.size) (i : Can Γ m) (j : Can Γ n)
    (a : Short Γ m) (b : Short Γ n)
    {k : {x // P x} → ℕ}
    {U : ∀ x : {x // P x}, Matrix (Fin (m x)) (Fin (n x)) ℤ}
    {V : ∀ x : {x // P x}, Matrix (Fin (n x)) (Fin (m x)) ℤ}
    (sk : Small (Γ.sub P).size k) (su : Compact (Γ.sub P) U) (sv : Compact (Γ.sub P) V)
    {F : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ → Matrix (Fin (n x)) (Fin (m x)) ℤ → ℕ → Prop}
    (complete : ∀ x : {x // P x}, F x (U x) (V x) (k x))
    (sound : ∀ x u v l, F x u v l → P x)
    (checks : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ)
      {U : ∀ x, Matrix (Fin (m (v x))) (Fin (n (v x))) ℤ}
      {V : ∀ x, Matrix (Fin (n (v x))) (Fin (m (v x))) ℤ} {k : Y → ℕ},
      Entries Δ U → Entries Δ V → Can Δ k → Test Δ fun x => F (v x) (U x) (V x) (k x)) :
    Test Γ P := by
  have e : ∀ᶠ c : Badge (Γ.sub P) in Filter.atTop, Can c.view k ∧ Entries c.view U ∧
      Entries c.view V ∧ Can c.view (fun x => m x) ∧ Can c.view (fun x => n x) := by
    filter_upwards [Badge.available _ sk,su,sv,Badge.short (a.pull (Query.incl Γ P)),
      Badge.short (b.pull (Query.incl Γ P))] with c d f g l r
    exact ⟨d,f,g,l,r⟩
  obtain ⟨c,d,f,g,l,r⟩ := e.exists
  refine Test.certify y c ?_
  intro Y Δ v tag t
  obtain ⟨z,hz,ez⟩ := Badge.scalar d y v t
  obtain ⟨A,hA,eA⟩ := Badge.matrix f l r y i j v t
  obtain ⟨B,hB,eB⟩ := Badge.matrix g r l y j i v t
  refine ⟨_,checks v hA hB hz,fun _ => sound _ _ _ _,fun x p u => ?_⟩
  rw [ez x p u,eA x p u,eB x p u]
  exact complete ⟨v x,p⟩

end WilliamsSSE.Paper.Machine
end
