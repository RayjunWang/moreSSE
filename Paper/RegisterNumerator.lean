import Paper.RegisterHop

/-! # Products in both directions along the chosen path -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Address (Label Node tuple matrix)
open Forms (rational)
variable {s n N d : ℕ} {w : Option (Fin s) → ℤ} {u v : Node s n N}
open Address (vertices)
open Routes

def reverseWord (B : ℕ → Board n) (m : ℕ) := word (fun i => B (m-1-i)) 0 m

theorem reverse_succ (B : ℕ → Board n) (m : ℕ) :
    reverseWord B (m+1) = B m * reverseWord B m := by
  unfold reverseWord
  have p := word_add (fun i => B (m+1-1-i)) 0 1 m
  rw [show (1:ℕ)+m=m+1 by omega,word_one,zero_add,Nat.sub_zero,
    Nat.add_sub_cancel] at p
  rw [Nat.add_sub_cancel,p]
  congr 1
  unfold word
  congr 2
  funext i
  exact congrArg B (by omega)

def via (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) :=
  position (Numbers.fin (vertices s n N)) (localStep w d n N) u v (vertices s n N)

def fStep (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) (i : ℕ) :=
  east w d (via w d u v i) (via w d u v (i+1))

def bStep (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) (i : ℕ) :=
  west w d (via w d u v i) (via w d u v (i+1))

def outward (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) (k : ℕ) :=
  Local.divide (d^k) (word (fStep w d u v) 0 k)
def inward (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) (k : ℕ) :=
  Local.divide (d^k) (reverseWord (bStep w d u v) k)

theorem outward_succ (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) (k : ℕ) :
    outward w d u v (k+1) = outward w d u v k * Local.divide d (fStep w d u v k) := by
  rw [outward,word_succ,zero_add,pow_succ,divide_product];rfl

theorem inward_succ (w : Option (Fin s) → ℤ) (d : ℕ) (u v : Node s n N) (k : ℕ) :
    inward w d u v (k+1) = Local.divide d (bStep w d u v k) * inward w d u v k := by
  rw [inward,reverse_succ,pow_succ',divide_product];rfl

end WilliamsSSE.Paper.Machine
end
