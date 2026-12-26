import Paper.AffineSamples

/-! # Binary inner products, their affine samples, and a majority test -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
open scoped BigOperators

abbrev B := ZMod 2

theorem cases_bit (x : B) : x = 0 ∨ x = 1 := by
  have a : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact a x

theorem bit_self (x : B) : x+x=0 := by rcases cases_bit x with rfl|rfl <;> decide

theorem avg_bit (f : B → ℚ) : avg f = (f 0 + f 1)/2 := by
  have h : (univ : Finset B) = {0,1} := by
    ext x
    simp only [mem_univ,mem_insert,mem_singleton,true_iff]
    exact cases_bit x
  rw [avg_value,h,sum_insert (by simp),sum_singleton]
  change _ / (Fintype.card (ZMod 2) : ℚ) = _
  rw [ZMod.card,Nat.cast_ofNat]

def inner (x r : Vec n) : B := ∑ i, x i * r i

def basis (j : Fin n) : Vec n := fun i => if i = j then 1 else 0

theorem inner_add (x a b : Vec n) : inner x (a+b) = inner x a + inner x b := by
  simp only [inner,Pi.add_apply,mul_add,sum_add_distrib]

theorem inner_basis (x : Vec n) (j : Fin n) : inner x (basis j) = x j := by
  simp [inner,basis]

abbrev Guess (k : ℕ) := B × Vec k

def truth (x : Vec n) (s : Table n k) : Guess k :=
  (inner x s.2, fun j => ∑ i, x i * s.1 (tap i j))

def affine (b : Guess k) (z : Vec k) := b.1 + inner b.2 z

theorem truth_spec (x : Vec n) (s : Table n k) (z : Vec k) :
    affine (truth x s) z = inner x (row s z) := by
  rw [row,inner_add]
  simp only [affine,truth,inner,toe,sum_mul,mul_sum,mul_assoc]
  rw [sum_comm (f := fun j i => x i * (s.1 (tap i j) * z j))]

def majority (p : Vec k → B) : B :=
  if 1/2 < avg (fun z => hit (p z = 1)) then 1 else 0

theorem majority_ok (p : Vec k → B) (v : B) (h : 1/2 < avg (fun z => hit (p z = v))) :
    majority p = v := by
  unfold majority
  rcases cases_bit v with rfl|rfl
  · have a : avg (fun z => hit (p z = 0)) + avg (fun z => hit (p z = 1)) = 1 := by
      rw [← avg_add,← avg_const (A:=Vec k) 1]
      apply avg_congr
      intro z
      rcases cases_bit (p z) with e|e <;> simp [e,hit]
    exact if_neg (by linarith)
  exact if_pos h

def view (p : Vec n → B) (s : Table n k) (b : Guess k) (j : Fin n) (z : Vec k) :=
  p (row s z + basis j) - affine b z

theorem view_correct (p : Vec n → B) (x : Vec n) (s : Table n k) (j : Fin n) (z : Vec k) :
    view p s (truth x s) j z = x j ↔ p (row s z + basis j) = inner x (row s z + basis j) := by
  rw [view,truth_spec,sub_eq_iff_eq_add,inner_add,inner_basis,add_comm (x j)]

def vote (p : Vec n → B) (s : Table n k) (b : Guess k) : Vec n :=
  fun j => majority (view p s b j)

end SSEID.Hill
end
