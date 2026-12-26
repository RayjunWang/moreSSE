import Paper.TimeSweep

/-! # Elimination in a product of cyclic groups using two-torsion columns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open WilliamsSSE.Signed (Mat)
open Machine (toggleEntry toggles)
open WilliamsSSE.Periods Finset
namespace Sweep
variable {N m k : ℕ} {E : Mat m m} {x y u : SG.Vector N} {i : Fin N}

theorem half_val {n : ℕ} [NeZero n] {a : Fin n} (h : a+a=0) (e : a≠0) :
    a.val+a.val = n := by
  have t := congrArg Fin.val h
  rw [Fin.val_add,Fin.val_zero] at t
  have g : a.val ≠ 0 := fun p => e (Fin.ext p)
  have w : n ≤ a.val+a.val := by
    by_contra! u
    rw [Nat.mod_eq_of_lt u] at t
    omega
  rw [Nat.mod_eq_sub_mod w,Nat.mod_eq_of_lt (by omega)] at t
  omega

theorem half_same (h : x+x=0) (g : y+y=0) (e : x i ≠ 0) (v : y i ≠ 0) :
    x i = y i := by
  have a : x i+x i=0 := congrFun h i
  have b : y i+y i=0 := congrFun g i
  have p := half_val a e
  have q := half_val b v
  exact Fin.ext (by omega)

def cancelAt (i : Fin N) (u x : SG.Vector N) := if x i = 0 then x else x-u

theorem cancel_binary (b : u+u=0) (g : x+x=0) :
    cancelAt i u x + cancelAt i u x=0 := by
  unfold cancelAt
  split
  · exact g
  · rw [sub_add_sub_comm,g,b,sub_zero]

theorem cancel_add (b : u+u=0) (g : x+x=0) (r : y+y=0) :
    cancelAt i u (x+y) = cancelAt i u x + cancelAt i u y := by
  by_cases q : x i = 0
  · by_cases s : y i = 0
    · simp [cancelAt,q,s]
    · simp [cancelAt,q,s,add_sub_assoc]
  by_cases s : y i = 0
  · simp [cancelAt,q,s,sub_add_eq_add_sub]
  have h : x i + y i = 0 := by
    rw [half_same g r q s]
    exact congrFun r i
  simp only [cancelAt,Pi.add_apply,h,if_true,if_neg q,if_neg s]
  rw [sub_add_sub_comm,b,sub_zero]

end Sweep

end WilliamsSSE.Paper.Fast
end
