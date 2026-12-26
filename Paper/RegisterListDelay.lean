import Paper.RegisterFoldRight
import Paper.ComparisonPack

/-! # One common integral delay for compressed lists -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open MulOpposite Corner Comparison
variable {D : Type} [Ring D] {Λ : Subring D} {z e f : D} {O : Object Λ z e}
  {u v : Loop O} {k i j : ℕ}

theorem acted (u v : Loop O) (j : ℕ) :
    v.val.forward * u.val.forward^j=(u^j*v).val.forward := by
  induction j with
  | zero => rw [pow_zero,mul_one,pow_zero,one_mul]
  | succ j ih => rw [pow_succ,← mul_assoc,ih,pow_succ' u,mul_assoc]; rfl

def stepTotal (l : List (Loop O × ℕ)) := (l.map Prod.snd).sum

def token (k : ℕ) (a : Loop O × ℕ) := (z^k*a.1.val.forward)^a.2

theorem collect (k : ℕ) (l : List (Loop O × ℕ)) :
    e*(l.map (fun a => op (token k a))).prod.unop =
      z^(k*stepTotal l)*(evaluate l).val.forward := by
  induction l with
  | nil =>
    change e*(1:D) = z^(k*0)*e
    simp
  | cons a l ih =>
    have h : stepTotal (a::l)=stepTotal l+a.2 := by simp [stepTotal,add_comm]
    rw [List.map_cons,List.prod_cons,unop_mul,unop_op,← mul_assoc,ih,h,
      token,((O.central _).pow_left _).mul_pow,← pow_mul,Nat.mul_add,pow_add]
    rw [mul_assoc,← mul_assoc (evaluate l).val.forward,
      ← ((O.central (evaluate l).val.forward).pow_left _).eq,mul_assoc _ (evaluate l).val.forward,
      acted,← mul_assoc]
    rfl

theorem cleared_eval (k : ℕ) (l : List (Loop O × ℕ))
    (h : ∀ a ∈ l, Cleared Λ z k a.1.val.forward a.1.val.back) :
    Cleared Λ z (k*stepTotal l) (evaluate l).val.forward (evaluate l).val.back := by
  induction l with
  | nil =>
    change Cleared Λ z (k*0) e e
    simpa [Cleared] using O.mem
  | cons a l ih =>
    have t := ih fun v w => h _ (List.mem_cons_of_mem _ w)
    have p := Corner.word (k:=k) (List.replicate a.2 a.1) (fun v e =>
      (List.mem_replicate.mp e).2.symm ▸ h a List.mem_cons_self)
    rw [List.length_replicate,List.prod_replicate,Nat.mul_comm] at p
    rw [show stepTotal (a::l) = stepTotal l+a.2 by simp [stepTotal,add_comm],Nat.mul_add]
    exact t.join p O.central

end WilliamsSSE.Paper.Machine
end
