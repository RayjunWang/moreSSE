import Paper.JourneyBounds

/-! # Reachability by bounded signed or nonnegative factorizations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}

open Relation
variable {p : Prop}

def Edge (p : Prop) (x y : Point m b) : Prop :=
  dest x=source y ∧ (p → Good (first y) ∧ Good (last y))

def Route (p : Prop) (b : ℕ) (F G : Board m) :=
  ∀ x : Point m b, dest x=F → ∃ y, ReflTransGen (Edge p) x y ∧ dest y=G

theorem Route.refl : Route p b F F := fun x h => ⟨x,.refl,h⟩

theorem Route.trans (s : Route p b F G) (t : Route p b G H) : Route p b F H := by
  intro x a
  obtain ⟨y,w,e⟩ := s x a
  obtain ⟨z,v,f⟩ := t y e
  exact ⟨z,w.trans v,f⟩

theorem Route.step (e : r ≤ m) (f : k ≤ m) {R : Pivot.Z r k} {S : Pivot.Z k r}
    (v : Pivot.Small b R) (w : Pivot.Small b S) (a : p → Good R ∧ Good S) :
    Route p b (pad e e (R*S)) (pad f f (S*R)) := by
  intro x h
  let y : Point m b := (Address.code (2^b) (pad e f R),Address.code (2^b) (pad f e S))
  have l : first y = pad e f R := cast_code (pad_small e f v)
  have u : last y = pad f e S := cast_code (pad_small f e w)
  refine ⟨y,.single ⟨?_,?_⟩,?_⟩
  · rw [h,source,l,u,pad_mul]
  · intro g
    rw [l,u]
    exact ⟨pad_good _ _ (a g).1,pad_good _ _ (a g).2⟩
  · rw [dest,l,u,pad_mul]

def Found (p : Prop) (b : ℕ) (F G : Board m) : Prop :=
  ∃ x y : Point m b, dest x=F ∧ dest y=G ∧ ReflTransGen (Edge p) x y

theorem Route.found (s : Route p b F G) (a : Pivot.Small b F) : Found p b F G := by
  let x : Point m b := (Address.code (2^b) 1, Address.code (2^b) F)
  have h : dest x = F := by
    change Address.matrix (Address.code (2^b) F) * Address.matrix (Address.code (2^b) (1:Board m))=F
    rw [cast_code a,cast_code ((Pivot.unit m).weaken (Nat.zero_le b)),Matrix.mul_one]
  obtain ⟨y,t,e⟩ := s x h
  exact ⟨x,y,h,e,t⟩

end Journey

end WilliamsSSE.Paper.Machine
end
