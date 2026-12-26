import Paper.OrbitFactors
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! # Finite filters represented on successive columns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
abbrev Col (n : ℕ) := Fin n → ℂ
variable {c v u : Col k}

def combo (x : Seq) (c : Col k) (i : ℕ) := ∑ j, x (i+j.val)*c j

def extend (c : Col k) (a : ℂ) : Col (k+1) := Fin.snoc c a
def pad (c : Col k) : Col (k+1) := Fin.cons 0 c

theorem snoc (x : Seq) (c : Col k) (a : ℂ) (i : ℕ) :
    combo x (extend c a) i = combo x c i + x (i+k)*a := by
  rw [combo,Fin.sum_univ_castSucc]
  simp only [extend,Fin.snoc_last,Fin.snoc_castSucc,Fin.val_last,Fin.val_castSucc,combo]

theorem shift (x : Seq) (c : Col k) (i : ℕ) :
    combo x (pad c) i = combo x c (i+1) := by
  rw [combo,Fin.sum_univ_succ]
  simp only [pad,Fin.cons_zero,Fin.cons_succ,mul_zero,zero_add,Fin.val_succ,combo]
  exact sum_congr rfl (fun j _ => by rw [show i+(j.val+1)=i+1+j.val by omega])

theorem sub (x : Seq) (c v : Col k) (i : ℕ) :
    combo x (c-v) i = combo x c i - combo x v i := by
  simp only [combo,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem scale_col (x : Seq) (c : Col k) (a : ℂ) (i : ℕ) :
    combo x (a • c) i = a * combo x c i := by
  simp only [combo,Pi.smul_apply,smul_eq_mul,mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem filter_col (x : Seq) (c : Col k) (a : ℂ) :
    combo (factor a x) c = factor a (combo x c) := by
  funext i
  simp only [combo,factor,sub_mul,sum_sub_distrib,mul_assoc,mul_sum]
  congr 1
  exact sum_congr rfl (fun j _ => by rw [show i+j.val+1 = i+1+j.val by omega])

def expand (a : ℂ) (v : Col k) : Col (k+1) := pad v - a • extend v 0

theorem expand_eq (x : Seq) (v : Col k) (a : ℂ) :
    combo x (expand a v) = factor a (combo x v) := by
  funext i
  rw [expand,sub,shift,scale_col,snoc,mul_zero,add_zero,factor]

theorem expand_top (a : ℂ) (v : Col (k+1)) :
    expand a v (Fin.last (k+1)) = v (Fin.last k) := by
  rw [expand,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,extend,Fin.snoc_last,mul_zero,sub_zero]
  change Fin.cons (α:=fun _ : Fin (k+2) => ℂ) (0:ℂ) v (Fin.succ (Fin.last k)) = _
  rw [Fin.cons_succ]

end WilliamsSSE.Paper.Orbit
end
