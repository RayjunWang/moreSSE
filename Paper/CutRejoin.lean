import Paper.CutPacket

/-! # Recovering the changed chart at the second entrance cut -/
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

variable {E : Matrix I I ℕ}

omit [Fintype J] in
theorem Plus.high (p : Plus A D E a u v) (e : E*E=0) (n : ℕ) :
    direct (rest A D a) (u+(a+1)) v n +
      (if a<n then E * direct (rest A D a) u v (n-a-1) else 0) =
    direct D (u+(a+1)) v n := by
  unfold direct
  by_cases h : n ≤ u+(a+1)+v
  · rw [if_pos h,if_pos h,← p.put e n]
    by_cases z : a < n
    · rw [if_pos z,if_pos z,if_pos (by omega)]
    rw [if_neg z,if_neg z]
  rw [if_neg h,if_neg h,if_pos (by omega),
    if_neg (by omega),Matrix.mul_zero,add_zero]

theorem Plus.finish (p : Plus A D E a u v) (e : E*E=0) :
    (fun n => cut (rest A D a) (u+(a+1)) v n + extra (rest A D a) E a u v n) =
      cut D (u+(a+1)) v := by
  funext n
  rw [blocks,blocks,extra_blocks,fromBlocks_add,p.high e,add_zero,add_zero,
    p.left u le_rfl,p.right v le_rfl,p.same]
  split <;> simp only [add_zero,rest]

end WilliamsSSE.Paper.Cuts
end
