import Paper.NamedCertificate

/-! # Changing the indicated period preserves the point map of a letter -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Periods Orbits
variable [NeZero d]
open Decoration
variable {xs : List (Request m n)} {e : D B ≃ₗ[ℤ] D A}
open scoped Fin.CommRing Fin.NatCast
variable {l : ℕ} [NeZero l] {x : Point d A} {y : Point l A} {f : Moves A B}

def Same (x : Point d A) (y : Point l A) :=
  ∀ j : ℤ, x.val (j:Fin d) = y.val (j:Fin l)

def Respects (f : Moves A B) : Prop :=
  ∀ {d l} [NeZero d] [NeZero l] {x : Point d A} {y : Point l A}, Same x y →
    Same ((f d).functor x) ((f l).functor y)

theorem read_same (p : Packing A U V) (h : Same x y) (j : ℤ) :
    p.read x j=p.read y j := by
  apply p.edge_eq
  · exact congrArg Prod.fst (h j)
  · have a := h (j+1)
    rw [Int.cast_add,Int.cast_one,Int.cast_add,Int.cast_one] at a
    exact congrArg Prod.fst a
  rw [Packing.value,Packing.value]
  exact congrArg Prod.snd (h j)

theorem slide_same (p : Packing A U V) (h : Same x y) (j : ℤ) :
    Packing.slide (p.read x) (p.closed x) j=Packing.slide (p.read y) (p.closed y) j := by
  have g := read_same p h j
  have t := read_same p h (j+1)
  rw [Int.cast_add,Int.cast_one,Int.cast_add,Int.cast_one] at t
  exact Patterns.Edge.ext (congrArg Patterns.Edge.mid g) (congrArg Patterns.Edge.dst g)
    (congrArg Patterns.Edge.mid t) (congrArg Patterns.Edge.b g) (congrArg Patterns.Edge.a t)

theorem change_same (p : Packing A U V) (q : Packing B V U) : Respects (change p q) := by
  intro d l _ _ x y h j
  exact congrArg (fun v => (v.src,(q.number v).val)) (slide_same p h j)

end WilliamsSSE.Paper.Named
end
