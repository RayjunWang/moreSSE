import Paper.NamedBases

/-! # Coding equivariant bijections by two inverse permutations and a phase vector -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]

abbrev Block (d : ℕ) [NeZero d] (A : Mat m m) (B : Mat n n) :=
  (Bases d A → Bases d B) × (Bases d B → Bases d A) × (Bases d A → Fin d)

@[instance_reducible] def blocks (d : ℕ) [NeZero d] (A : Mat m m) (B : Mat n n) :
    Fintype (Block d A B) :=
  letI := bases d A
  letI := bases d B
  letI := baseEq d A
  letI := baseEq d B
  inferInstance

def valid (p : Block d A B) : Bool :=
  letI := bases d A
  letI := bases d B
  letI := baseEq d A
  letI := baseEq d B
  decide ((∀ x, p.2.1 (p.1 x)=x) ∧ (∀ y, p.1 (p.2.1 y)=y))

theorem valid_iff (p : Block d A B) :
    valid p=true ↔ (∀ x, p.2.1 (p.1 x)=x) ∧ (∀ y, p.1 (p.2.1 y)=y) := by
  simp only [valid,decide_eq_true_eq]

def arrange (p : Block d A B) (h : valid p=true) : Bases d A ≃ Bases d B :=
  ⟨p.1,p.2.1,((valid_iff p).mp h).1,((valid_iff p).mp h).2⟩

noncomputable def applyBlock (p : Block d A B) (h : valid p=true) :
    Iso (wheel d A) (wheel d B) := Iso.arrange (arrange p h) p.2.2

theorem apply_move (p : Block d A B) (h : valid p=true)
    (x : Bases d A) (j : Fin d) :
    (applyBlock p h).e (rotate x.val j) = rotate (p.1 x).val (p.2.2 x+j) := by
  change (applyBlock p h).e ((wheel d A).move x.val j) = _
  rw [Iso.comm]
  change (wheel d B).move ((wheel d B).move
    (p.1 ((wheel d A).origin x.val)).val
    (p.2.2 ((wheel d A).origin x.val)+(wheel d A).phase x.val)) j=_
  rw [Wheel.origin_base,Wheel.phase_base,add_zero,Wheel.add]
  rfl

end WilliamsSSE.Paper.Named
end
