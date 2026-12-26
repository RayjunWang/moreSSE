import Paper.StableCross

/-! # Stable time on a filtered matrix algebra -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order WilliamsSSE.Filtered Williams.PositiveDelay
variable {J Z : Type} [Fintype J] [DecidableEq J] [PartialOrder Z]
  {A : Matrix J J ℤ} {l : J → Z} {n m q k : ℕ}

abbrev marks (A : Matrix J J ℤ) (l : J → Z) :=
  (algebra A l).val

theorem record (X : ring A l) : marks A l (embed A l X) = up X.val := rfl

theorem dim (A : Matrix J J ℤ) (l : J → Z) :
    finrank ℚ (algebra A l) ≤ Fintype.card J * Fintype.card J :=
  (Submodule.finrank_le (algebra A l).toSubmodule).trans_eq (Filtered.rank J)

def period (h : Allowed l l (A^q)) := embed A l (Filtered.time h)

theorem period_val (h : Allowed l l (A^q)) : (period h).val=up A^q := by
  rw [← map_pow];rfl

def length (J : Type) [Fintype J] := Fintype.card J * Fintype.card J + 1

theorem choose_projection (h : Allowed l l (A^q)) :
    ∃ P, Projection (period h) P (length J) :=
  projection (central h) ((dim A l).trans (Nat.le_succ _))

variable {h : Allowed l l (A^q)} {P : algebra A l}

theorem Projection.hits (p : Projection (period h) P (length J)) :
    up A^(length J)*P.val=up A^(length J) := by
  have g : up A^(q*length J)*(P.val-1)=0 := by
    rw [mul_sub,mul_one,sub_eq_zero,pow_mul,← period_val h]
    exact congrArg Subtype.val p.right
  have t := WilliamsSSE.Order.zero_pow (n:=length J)
    (by rw [Filtered.rank];exact Nat.le_succ _) g
  rwa [mul_sub,mul_one,sub_eq_zero] at t

theorem Projection.support (p : Projection (period h) P (length J)) :
    P.val*(up A^length J)=up A^length J := by
  rw [← ((show Commute (up A) P.val from P.property.1).pow_left _).eq]
  exact p.hits

end WilliamsSSE.Paper.StableOrder
end
