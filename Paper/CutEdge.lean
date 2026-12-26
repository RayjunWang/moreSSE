import Paper.CutBlocks

/-! # A specified mark edge and its exact column multiplier -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ

theorem mark_route (p : FiniteList F) {i j : I} (ne : i ≠ j) (a : ℕ) (safe : k ≤ a) :
    let E := single i j (1 : ℕ)
    Carried k o c (fun n => F n + pulse (core J E) a n)
      (reroute a (core J E) F) (transvection i j ((X : S)^(a+1))) 1 := by
  let E := single i j (1 : ℕ)
  have e : E*E=0 := by simp [E,Ne.symm ne]
  have h := Decoration.route_action (o:=paint o c J) (blank:=c) p
    (core_sq (J:=J) e) a (.inl safe)
  have l := h.1.select _ _ (finite_move E a) (move_core E a)
  have b := h.2.select (first I J) 1 FiniteM.one (by rw [Matrix.one_mul,Matrix.mul_one])
  rw [Matrix.one_mul] at l b
  unfold E at l
  rw [move_single] at l
  refine ⟨Both.shear ne _ l,?_⟩
  rw [transpose_one]
  exact .one b

end WilliamsSSE.Paper.Cuts
end
