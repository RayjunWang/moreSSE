import Paper.CharacterProjection

/-!
# Semi-decision of one signed path step with the prescribed residue
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

variable {n j : α → ℕ} {x y : α → Node}

theorem next (hj : Primrec j) (hn : Primrec n) (hx : Primrec x) (hy : Primrec y) :
    Semi (fun z => Node.Next (rule (j z)) (n z) (x z) (y z)) := by
  let W (z : α × (Digits × Digits)) :=
    let P := read (x z.1).1 (y z.1).1 z.2.1
    let Q := read (y z.1).1 (x z.1).1 z.2.2
    let d := j z.1
    Node.square (x z.1) = P * Q ∧ Node.square (y z.1) = Q * P ∧
      Node.forward (n z.1) (x z.1) = P * Node.forward (n z.1) (y z.1) ∧
      Node.residue d (x z.1) = (rule d).cost P Q + Node.residue d (y z.1)
  have p : Primrec (Prod.fst : α × (Digits × Digits) → α) := fst
  have a := hx.comp p
  have b := hy.comp p
  have m₀ := fst.comp a
  have m₁ := fst.comp b
  have R := ZEffective.digits (fun z => (x (Prod.fst z)).1) m₁ (fst.comp snd)
  have S := ZEffective.digits (fun z => (y (Prod.fst z)).1) m₀ (snd.comp snd)
  have A₀ := ZEffective.digits (fun z => (x (Prod.fst z)).1) m₀ (fst.comp (snd.comp a))
  have A₁ := ZEffective.digits (fun z => (y (Prod.fst z)).1) m₁ (fst.comp (snd.comp b))
  have F₀ := ZEffective.digits (fun z => (x (Prod.fst z)).1) (hn.comp p)
    (fst.comp (snd.comp (snd.comp a)))
  have F₁ := ZEffective.digits (fun z => (y (Prod.fst z)).1) (hn.comp p)
    (fst.comp (snd.comp (snd.comp b)))
  have res := residue (hj.comp p) m₀ m₁ (fst.comp snd) (snd.comp snd)
    (snd.comp (snd.comp (snd.comp a))) (snd.comp (snd.comp (snd.comp b)))
  have e : PrimrecPred W :=
    (ZEffective.eq m₀ m₀ A₀ (R.mul m₁ S)).and ((ZEffective.eq m₁ m₁ A₁ (S.mul m₀ R)).and
      ((ZEffective.eq m₀ (hn.comp p) F₀ (R.mul m₁ F₁)).and res))
  refine Semi.witness e fun z => ?_
  rw [Scheme.next_iff]
  exact ⟨fun ⟨i,k,h⟩ => ⟨(i,k),h⟩,fun ⟨⟨i,k⟩,h⟩ => ⟨i,k,h⟩⟩

end WilliamsSSE.Paper.CharacterAlgorithm
end
