import Paper.NamedRows

/-! # Enumeration and ordering of periodic orbits by their first cyclic word -/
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

abbrev Bases (d : ℕ) [NeZero d] (A : Mat m m) := (wheel d A).Base

def precedes (x y : Exact d A) : Bool := earlier (text x.val) (text y.val)

theorem precedes_iff (x y : Exact d A) : precedes x y = true ↔ x<y :=
  earlier_iff _ _

def minimal (x : Exact d A) : Bool :=
  decide (∀ i : Fin d, i≠0 → precedes (rotate x 0) (rotate x i)=true)

theorem minimal_iff (x : Exact d A) :
    minimal x=true ↔ Orders.Least ((wheel d A).move x) 0 := by
  simp only [minimal,decide_eq_true_eq,precedes_iff]
  exact Iff.rfl

@[instance_reducible] def bases (d : ℕ) [NeZero d] (A : Mat m m) : Fintype (Bases d A) :=
  letI := points d A
  Fintype.ofEquiv {x : Exact d A // minimal x=true}
    (show {x : Exact d A // minimal x=true} ≃ Bases d A from
      ⟨fun x => ⟨x.val,(minimal_iff x.val).mp x.property⟩,
        fun x => ⟨x.val,(minimal_iff x.val).mpr x.property⟩,fun _ => rfl,fun _ => rfl⟩)

def baseEq (d : ℕ) [NeZero d] (A : Mat m m) : DecidableEq (Bases d A) :=
  fun x y => decidable_of_iff (x.val.val.val=y.val.val.val)
    ⟨fun p => Subtype.ext (Subtype.ext (Subtype.ext p)),fun p => by rw [p]⟩

def before (x y : Bases d A) : Bool := precedes x.val y.val

theorem before_iff (x y : Bases d A) : before x y=true ↔ x<y :=
  precedes_iff x.val y.val

end WilliamsSSE.Paper.Named
end
