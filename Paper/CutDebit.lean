import Paper.CutExtra

/-! # The available edge forced by positivity of the new return list -/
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

/-- Coefficient form of I − F' = (I + t^(a+1) E)(I − F).
The two boundary identities are only required in the tails. -/
structure Plus (A D : Chart I J) (E : M) (a u v : ℕ) : Prop where
  same : D.graph = A.graph
  low : ∀ n, D.F n + pulse E a n = A.F n + if a < n then E * A.F (n-a-1) else 0
  left : ∀ n ≥ u, D.enter (n+(a+1)) = A.enter (n+(a+1)) + E * A.enter n
  right : ∀ n ≥ v, D.leave n = A.leave n

def rest (A D : Chart I J) (a : ℕ) : Chart I J :=
  { A with F := fun n => if n=a then D.F a else A.F n }

variable {E : Matrix I I ℕ}

omit [Fintype J] in
theorem Plus.take (p : Plus A D E a u v) (n : ℕ) :
    (rest A D a).F n + pulse E a n = A.F n := by
  by_cases h : n = a
  · subst n
    simpa [rest,pulse] using p.low a
  simp [rest,pulse,h]

omit [Fintype J] in
theorem Plus.same_row (p : Plus A D E a u v) (e : E*E=0) (n : ℕ) :
    E * (rest A D a).F n = E * A.F n := by
  have z : E * pulse E a n = 0 := by unfold pulse; split <;> simp [e]
  rw [← p.take n,Matrix.mul_add,z,add_zero]

omit [Fintype J] in
theorem Plus.put (p : Plus A D E a u v) (e : E*E=0) (n : ℕ) :
    (rest A D a).F n + (if a < n then E * (rest A D a).F (n-a-1) else 0) = D.F n := by
  refine add_right_cancel (show _ + pulse E a n = _ + pulse E a n from ?_)
  rw [p.low n,add_right_comm,p.take n,p.same_row e]

omit [Fintype I] in
theorem rest_tails (p : Tails A u v) (d : a ≤ u) (D : Chart I J) :
    Tails (rest A D a) u v := by
  refine ⟨p.left,p.right,fun i hi j hj => ?_⟩
  simpa only [rest,if_neg (show i+j+1 ≠ a by omega)] using p.through i hi j hj

end WilliamsSSE.Paper.Cuts
end
