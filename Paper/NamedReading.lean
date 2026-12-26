import Paper.NamedReduce

/-! # Correctness at the supplied length, including overlong and malformed words -/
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

def MapsWord (f : Moves A B) (r : Request m n) :=
  ∃ x : Point (r.1.1+1) A, x.val=r.1.2 ∧
    ∀ j : ℤ, r.2.2 (j:Fin (r.2.1+1))=((f (r.1.1+1)).functor x).val (j:Fin (r.1.1+1))

theorem mapsWord_iff (w : Respects f) (r : Request m n) :
    MapsWord f r ↔ ∃ (d : ℕ) (_ : NeZero d), Sends r (f d).iso := by
  constructor
  · rintro ⟨x,h,k⟩
    obtain ⟨d,i,a,g⟩ := least_exact x
    exact ⟨d,i,a,fun j => by rw [← h];exact g j,fun j => (k j).trans (w g j)⟩
  rintro ⟨d,i,a,h,k⟩
  let x : Point (r.1.1+1) A := ⟨r.1.2,fit_other (x:=a.val) h⟩
  have g : Same x a.val := h
  exact ⟨x,rfl,fun j => (k j).trans (w g j).symm⟩

def Answers (f : Moves A B) (xs : List (Request m n)) :=
  ∀ r ∈ xs, MapsWord f r

theorem answers_iff (w : Delayed A B k U f) :
    Answers f xs ↔ Responds f xs :=
  forall_congr' fun r => forall_congr' fun _ => mapsWord_iff (delayed_same w) r

end WilliamsSSE.Paper.Named
end
