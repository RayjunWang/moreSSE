import Paper.SchurAgree

/-! # Applying the last row shear and the torus -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Williams.Congruence.Slots

def Admits (h : 0 < N) : List ℕ → Table (RingAt N) → Prop
  | [], _ => True
  | p::l, M => aug h (M p p)=1 ∧ Admits h l (eliminate M p)

def inverseDet : List ℕ → Table (RingAt N) → RingAt N
  | [], _ => 1
  | p::l, M => inverseDet l (eliminate M p)*recip (M p p)

def firstWord (M : Table (RingAt N)) (p k : ℕ) (l : List ℕ) :=
  diagWord M p k * (family _).row p (right M p) l

theorem right_dot (M : Table (RingAt N)) (p : ℕ) (l : List ℕ) (f : Vec (RingAt N)) :
    dot l (right M p) f=recip (M p p)*dot l (M p) f := by
  have w : right M p=(fun i => recip (M p p)*M p i) := by
    funext i
    rw [right,mul_comm]
  rw [w,dot_scale]

theorem first_eval (pk : p ≠ k) (pn : p ∉ l) (g : aug h (M p p)=1)
    (f : Vec (RingAt N)) (i : ℕ) :
    project (firstWord M p k l) f i =
      if i=p then dot (p::l) (M p) f
      else if i=k then recip (M p p)*f k else f i := by
  rw [firstWord,diagWord,map_mul,Equiv.Perm.mul_apply,diagonal_apply pk (reciprocal g),
    row_apply pn]
  by_cases e : i=p
  · subst i
    rw [if_pos rfl,weight,if_pos rfl,Restriction.single_eq,right_dot,dot_cons,mul_add,
      ← mul_assoc,reciprocal g,one_mul,add_comm]
  rw [if_neg e,weight,if_neg e,Restriction.single_ne (Ne.symm e),zero_add]
  split
  · rename_i w;rw [w]
  rw [one_mul]

theorem next_dot (M : Table (RingAt N)) (l : List ℕ) (i p : ℕ) (f : Vec (RingAt N)) :
    dot l (eliminate M p i) f=dot l (M i) f-left M p i*dot l (M p) f := by
  have w : eliminate M p i = M i+(fun j => -left M p i*M p j) := by
    funext j
    rw [Pi.add_apply,eliminate];ring
  rw [w,dot_add,dot_scale];ring

end WilliamsSSE.Paper.SchurLift
end
