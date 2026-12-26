import Paper.CutDebit

/-! # The fixed additional edges contributed by a mark shear -/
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

def extra (P : Chart I J) (E : M) (a u v n : ℕ) : B :=
  if a < n then core J E * cut P u v (n-a-1) else 0

omit [Fintype I] [Fintype J] in
theorem pulse_core (E : M) (a n : ℕ) : pulse (core J E) a n = core J (pulse E a n) := by
  by_cases h : n=a <;> simp [pulse,h,core,fromBlocks_zero]

omit [Fintype J] in
theorem Plus.remove (p : Plus A D E a u v) (h : a ≤ u) :
    (fun n => cut (rest A D a) u v n + pulse (core J E) a n) = cut A u v := by
  funext n
  have q : direct (rest A D a) u v n + pulse E a n = direct A u v n := by
    by_cases t : n ≤ u+v
    · simpa only [direct,if_pos t] using p.take n
    simp [direct,t,pulse,show n ≠ a by omega]
  rw [blocks,blocks,pulse_core,core,fromBlocks_add,q,add_zero,add_zero,add_zero]
  rfl

theorem finite_extra (P : Chart I J) (E : M) (a u v : ℕ) :
    FiniteList (extra P E a u v) := by
  obtain ⟨b,h⟩ := cut_finite P u v
  refine ⟨b+a+1,fun n t => ?_⟩
  rw [extra,if_pos (by omega),h _ (by omega),Matrix.mul_zero]

theorem kills_extra (P : Chart I J) (E : M) (a u v : ℕ) (X : Matrix I J ℕ) (n : ℕ) :
    gate X * extra P E a u v n = 0 := by
  unfold extra
  split
  · rw [← Matrix.mul_assoc,gate_core,Matrix.zero_mul]
  rw [Matrix.mul_zero]

theorem extra_blocks (P : Chart I J) (E : M) (a u v n : ℕ) :
    extra P E a u v n =
      fromBlocks (if a < n then E * direct P u v (n-a-1) else 0)
        (if n=u+(a+1) then E * P.enter u else 0) 0 (0 : Matrix J J ℕ) := by
  by_cases t : a < n
  · rw [extra,if_pos t,if_pos t,core,blocks,fromBlocks_multiply]
    simp only [show n-a-1 = u ↔ n=u+(a+1) by omega]
    split_ifs <;> simp
  rw [extra,if_neg t,if_neg t,if_neg (by omega),fromBlocks_zero]

end WilliamsSSE.Paper.Cuts
end
