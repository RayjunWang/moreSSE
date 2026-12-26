import Paper.TimeFilter

/-! # Decoding the rank of an element of a subset -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
open scoped Classical
variable {S : ∀ x, Fin (n x) → Prop}

theorem Brief.specIndex {i : ∀ x, Fin (n x)} (r : Brief Γ n)
    (p : Filtered Γ (fun x j => i x=j)) : Index Γ i := by
  refine (r.sumFin (u:=fun x j => bit (i x=j)*j.val) ?_).congr (fun x => ?_)
  · intro Y Δ v j t
    exact (p v t).can.mul t.can
  simp [bit,ite_mul]

theorem Filtered.locate (p : Filtered Γ S) (r : Brief Γ n) :
    Locate (p.labels r) (n:=n) (fun _ => Subtype.val) := by
  intro Y Δ v i c
  have h : Can Δ (fun y => ordinal (S (v y)) (i y).val) := c.index.can
  apply (r.pull v).specIndex
  intro Z Θ w j t
  have a := (p.pull (v.comp w)).rank (r.pull (v.comp w)) t
  refine ((p (v.comp w) t).and ((h.pull w).eq a.can)).congr fun z => ?_
  change (S (v (w z)) (j z) ∧ ordinal (S (v (w z))) (i (w z)).val =
    ordinal (S (v (w z))) (j z)) ↔ (i (w z)).val=j z
  constructor
  · rintro ⟨e,b⟩
    have u : i (w z)=⟨j z,e⟩ := (numbering (S (v (w z)))).injective (Fin.ext b)
    exact congrArg Subtype.val u
  · intro e
    rw [← e]
    exact ⟨(i (w z)).property,rfl⟩

end WilliamsSSE.Paper.Fast
end
