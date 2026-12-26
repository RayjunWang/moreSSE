import Paper.OrderLoopUnits
import Paper.OrderInputs

/-! # Reading a generating list through a faithful representation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open WilliamsSSE.Order Corner Module
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E} {z e f : E}
  {s d r n : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}

/-- Every entry of an ordered output list has a lift. -/
theorem prelist {N M : Type} (u : N → M) (L : List M)
    (p : ∀ x ∈ L, ∃ y, u y=x) : ∃ T : List N, T.map u=L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons x l ih =>
    obtain ⟨y,h⟩ := p x (List.mem_cons_self ..)
    obtain ⟨t,w⟩ := ih (fun a f => p a (List.mem_cons_of_mem _ f))
    exact ⟨y::t,by rw [List.map_cons,h,w]⟩

def Generates {N : Type} [Monoid N] (T : List N) :=
  ∀ x : N, x ∈ Submonoid.closure {y | y ∈ T}

theorem faithful_list {N M : Type} [Monoid N] [Monoid M]
    (u : N →* M) (h : Function.Injective u) (L : List M)
    (p : ∀ x : M, x ∈ Submonoid.closure {y | y ∈ L} ↔ ∃ y, u y=x) :
    ∃ T : List N, T.map u=L ∧ Generates T := by
  obtain ⟨T,rfl⟩ := prelist u L (fun x f => (p x).mp (Submonoid.subset_closure f))
  let S : Submonoid N := Submonoid.closure {x | x ∈ T}
  refine ⟨T,rfl,fun x => ?_⟩
  have m : Submonoid.closure {y | y ∈ T.map u} ≤ S.map u := by
    apply Submonoid.closure_le.mpr
    intro y hy
    obtain ⟨a,f,rfl⟩ := List.mem_map.mp hy
    exact ⟨a,Submonoid.subset_closure f,rfl⟩
  obtain ⟨a,f,e⟩ := m ((p (u x)).mpr ⟨x,rfl⟩)
  exact h e ▸ f

theorem loops (p : Input Λ z o d r) (u : Data Λ o e b) (O : Object Λ z e) :
    ∃ T : List (Loop O),
      T.map (projection O b) = Local.generateAut (Local.coeff o z) d r (model o b) ∧
      Generates T :=
  faithful_list _ (faithful O b) _ (Corner.generates p u O)

end WilliamsSSE.Paper.OrderLocalization
end
