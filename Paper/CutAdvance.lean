import Paper.CutTails

/-! # One layer of the finite-cut normalization -/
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

theorem crossed (p : Tails A u v) (n : ℕ) :
    (if u < n then gate (A.enter u) * base A u v (n-u-1) else 0) =
      fromBlocks (if n=u+v+1 then A.enter u * A.leave v else 0)
        (if n=u+1 then A.enter (u+1) else 0) 0 (0 : Matrix J J ℕ) := by
  rw [p.left u le_rfl]
  by_cases h : u < n
  · rw [if_pos h,gate,base,fromBlocks_multiply]
    simp only [show n-u-1=v ↔ n=u+v+1 by omega,show n-u-1=0 ↔ n=u+1 by omega]
    split_ifs <;> simp
  rw [if_neg h,if_neg (show n ≠ u+v+1 by omega),if_neg (show n ≠ u+1 by omega),
    fromBlocks_zero]

theorem advance (p : Tails A u v) :
    reroute u (gate (A.enter u)) (base A u v) = cut A (u+1) v := by
  funext n
  rw [reroute,crossed p,base,fromBlocks_add,blocks,fresh p]
  simp only [zero_add,add_zero]

omit [Fintype I] [Fintype J] in
theorem sum_finite (p : FiniteList F) (q : FiniteList G) :
    FiniteList (fun n => F n + G n) := by
  obtain ⟨i,h⟩ := p
  obtain ⟨j,g⟩ := q
  exact ⟨i+j,fun n t => by simp only [h n (by omega),g n (by omega),add_zero]⟩

end WilliamsSSE.Paper.Cuts
end
