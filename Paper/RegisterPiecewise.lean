import Paper.RegisterAssemble

/-! # Combining piecewise descriptions of rational data -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {V : X → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℚ (V x)]
  {o : ∀ x, Basis (Fin (n x)) ℚ (V x)} {z w : ∀ x, V x}
  {Λ : ∀ x, AddSubgroup (V x)}

theorem Ratio.split {q : X → ℚ} (P : X → Prop)
    (v : Ratio (Γ.sub P) (fun x => q x)) (w : Ratio (Γ.sub fun x => ¬ P x) (fun x => q x)) :
    Ratio Γ q := by
  classical
  obtain ⟨a,b,c,d,h,k⟩ := v
  obtain ⟨e,f,g,i,j,l⟩ := w
  let r (x : X) := if s : P x then a ⟨x,s⟩ else e ⟨x,s⟩
  let t (x : X) := if s : P x then d ⟨x,s⟩ else i ⟨x,s⟩
  refine ⟨r,Brief.split P (b.congr fun y => by simp [r,y.property])
    (f.congr fun y => by simp [r,y.property]),?_,t,
    Brief.split P (h.congr fun y => by simp [t,y.property])
    (j.congr fun y => by simp [t,y.property]),?_⟩
  · intro x
    unfold r
    split
    · exact c _
    · exact g _
  intro x
  by_cases y : P x
  · rw [show r x=a ⟨x,y⟩ from dif_pos y,show t x=d ⟨x,y⟩ from dif_pos y]
    exact k ⟨x,y⟩
  rw [show r x=e ⟨x,y⟩ from dif_neg y,show t x=i ⟨x,y⟩ from dif_neg y]
  exact l ⟨x,y⟩

theorem Coordinates.split (P : X → Prop)
    (v : Coordinates (Γ.sub P) (fun x => o x) (fun x => z x))
    (w : Coordinates (Γ.sub fun x => ¬ P x) (fun x => o x) (fun x => z x)) :
    Coordinates Γ o z := by
  intro Y r i
  exact Ratio.split (fun y => P (r y))
    (v (fun y : {y // P (r y)} => ⟨r y.val,y.property⟩) (fun y => i y))
    (w (fun y : {y // ¬ P (r y)} => ⟨r y.val,y.property⟩) (fun y => i y))

theorem Coordinates.add (h : Coordinates Γ o z) (k : Coordinates Γ o w) :
    Coordinates Γ o (fun x => z x+w x) :=
  fun _ v i => ((h v i).add (k v i)).congr fun _ => by rw [map_add];rfl

end WilliamsSSE.Paper.Machine
end
