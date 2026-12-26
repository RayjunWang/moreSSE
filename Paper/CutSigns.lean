import Paper.CutSequence

/-! # Negative shears from the forward coefficient equations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype I] [Fintype J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ
variable {A D P : Chart I J}

/-- The negative sign in the source is written without subtraction in ℕ. -/
structure Minus (A D : Chart I J) (E : M) (a u v : ℕ) : Prop where
  same : D.graph = A.graph
  low : ∀ n, D.F n + (if a < n then E * A.F (n-a-1) else 0) = A.F n + pulse E a n
  left : ∀ n ≥ u, D.enter (n+(a+1)) + E * A.enter n = A.enter (n+(a+1))
  right : ∀ n ≥ v, D.leave n = A.leave n

variable {E : Matrix I I ℕ}

omit [Fintype J] in
theorem Minus.entry (p : Minus A D E a u v) (e : E*E=0) {n : ℕ} (h : u+(a+1) ≤ n) :
    E * D.enter n = E * A.enter n := by
  have f := p.left (n-(a+1)) (by omega)
  rw [Nat.sub_add_cancel (show a+1 ≤ n by omega)] at f
  rw [← f,Matrix.mul_add,← Matrix.mul_assoc,e,Matrix.zero_mul,add_zero]

omit [Fintype J] in
theorem Minus.return_eq (p : Minus A D E a u v) (e : E*E=0) (n : ℕ) :
    E * D.F n = E * A.F n := by
  have f := congrArg (fun M' => E * M') (p.low n)
  have z : E * pulse E a n = 0 := by unfold pulse; split <;> simp [e]
  simp only [Matrix.mul_add,z,add_zero] at f
  split at f <;> simpa only [← Matrix.mul_assoc,e,Matrix.zero_mul,Matrix.mul_zero,add_zero] using f

omit [Fintype J] in
theorem Minus.turn (p : Minus A D E a u v) (e : E*E=0) :
    Plus D A E a (u+(a+1)) v := by
  refine ⟨p.same.symm,fun n => ?_,fun n hn => ?_,fun n hn => (p.right n hn).symm⟩
  · rw [p.return_eq e,(p.low n).symm]
  rw [p.entry e hn,p.left n (by omega)]

end WilliamsSSE.Paper.Cuts
end
