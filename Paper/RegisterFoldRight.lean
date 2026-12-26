import Paper.RegisterAct

/-! # A list of readable factors acting from the right -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
  {s t r : X → ℕ} {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {b : ∀ x, Basis (Fin (t x)) ℚ (F x)}
  {z w e f : ∀ x, E x} {Λ : ∀ x, Subring (E x)} {Ω : ∀ x, Subring (F x)}
  {π : ∀ x, E x →+* F x}

open MulOpposite

theorem Compact.map {I : X → Type} {u : ∀ x, List (I x)} {W : ∀ x, I x → Board (n x)}
    (s : Short Γ n) (t : Short Γ (fun x => (u x).length))
    (p : Compact (positions Γ (fun x => (u x).length)) (fun z => W z.1 ((u z.1).get z.2))) :
    Compact Γ (fun x => ((u x).map (W x)).prod) := by
  let v (x : X) := (u x).map (W x)
  have b : Short Γ (fun x => (v x).length) := by simpa [v] using t
  let g : Positions (fun x => (v x).length) → Positions (fun x => (u x).length) :=
    fun z => ⟨z.1,z.2.val,by simpa [v] using z.2.isLt⟩
  exact Compact.prod (u:=v) s b ((p.after g).congr fun z => by simp [v,g])

theorem Action.prod {I : X → Type} {u : ∀ x, List (I x)} {W : ∀ x, I x → E x}
    (l : Short Γ s) (t : Short Γ (fun x => (u x).length))
    (p : Action (positions Γ (fun x => (u x).length))
      (fun z => o z.1) (fun z => W z.1 ((u z.1).get z.2))) :
    Action Γ o (fun x => ((u x).map (fun a => op (W x a))).prod.unop) := by
  obtain ⟨a,b⟩ := p.canonical
  refine ⟨_,Compact.map (W:=fun x i => rightTable (o x) (W x i)) (u:=u) l t a,?_⟩
  intro x
  rw [op_unop,map_list_prod,map_list_prod,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro i h
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp h
  exact b ⟨x,j⟩

theorem OrderData.delay (d : OrderData Γ Λ o) (c : Coordinates Γ o z)
    (m : ∀ x, z x ∈ Λ x) (h : ∀ x y, Commute (z x) y)
    (p : Coordinates Γ o w) (t : Small Γ.size a) :
    Coordinates Γ o (fun x => z x^a x*w x) :=
  (((d.action c m).pow t d.size).run p d.size).congr fun x =>
    ((h x (w x)).pow_left _).eq.symm

end WilliamsSSE.Paper.Machine
end
