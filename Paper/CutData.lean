import Paper.CutEdge

/-! # Independent entrance and exit cuts for a general finite internal graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type}
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ

/-- All lists are indexed by degree minus one. Thus F 0 counts
unit returns and the constant coefficient is zero. -/
structure Chart (I J : Type) where
  F : ℕ → Matrix I I ℕ
  enter : ℕ → Matrix I J ℕ
  leave : ℕ → Matrix J I ℕ
  graph : Matrix J J ℕ

variable {A : Chart I J}

def Chart.turn (A : Chart I J) : Chart I J :=
  ⟨fun n => (A.F n)ᵀ,fun n => (A.leave n)ᵀ,fun n => (A.enter n)ᵀ,A.graphᵀ⟩

def direct (A : Chart I J) (u v n : ℕ) : M :=
  if n ≤ u+v then A.F n else 0

def base (A : Chart I J) (u v n : ℕ) : B :=
  fromBlocks (direct A u v n) 0 (if n=v then A.leave v else 0)
    (if n=0 then A.graph else 0)

def cut (A : Chart I J) (u v n : ℕ) : B :=
  base A u v n + pulse (gate (A.enter u)) u n

theorem blocks (A : Chart I J) (u v n : ℕ) :
    cut A u v n = fromBlocks (direct A u v n) (if n=u then A.enter u else 0)
      (if n=v then A.leave v else 0) (if n=0 then A.graph else 0) := by
  by_cases e : n=u <;> simp [cut,base,pulse,gate,e,fromBlocks_add]

theorem cut_flip (A : Chart I J) (u v : ℕ) :
    Subdivision.flip (cut A u v) = cut A.turn v u := by
  funext n
  simp only [Subdivision.flip,blocks,fromBlocks_transpose,direct,Chart.turn,
    Nat.add_comm u v]
  split_ifs <;> simp

theorem cut_finite (A : Chart I J) (u v : ℕ) : FiniteList (cut A u v) := by
  refine ⟨u+v+1,fun n hn => ?_⟩
  rw [blocks,direct,if_neg (by omega),if_neg (by omega),if_neg (by omega),
    if_neg (by omega),fromBlocks_zero]

theorem base_finite (A : Chart I J) (u v : ℕ) : FiniteList (base A u v) := by
  refine ⟨u+v+1,fun n hn => ?_⟩
  rw [base,direct,if_neg (by omega),if_neg (by omega),if_neg (by omega),fromBlocks_zero]

end WilliamsSSE.Paper.Cuts
end
