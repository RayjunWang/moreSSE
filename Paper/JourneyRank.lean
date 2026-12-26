import Paper.JourneyCompute

/-! # Equality of the nonsingular ranks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}
open WilliamsSSE.Signed (Chain)
variable {N s : ℕ} {A : Board m} {B : Board n} {C : Board r}
  {P : Pivot.Z m n} {Q : Pivot.Z n m} {U : Pivot.Z n r} {V : Pivot.Z r n}
  {x y z w : SG.Vector N}

theorem rank_le (p : P*Q=A^k) (a : A.det≠0) : m ≤ n := by
  have e : Q.mulVec.Injective := by
    intro x y h
    apply Matrix.mulVec_injective_of_det_ne_zero (M:=A^k)
      (by rw [det_pow];exact pow_ne_zero _ a)
    rw [← p,← mulVec_mulVec,← mulVec_mulVec,h]
  have y := (mulVec_injective_iff.mp e).fintype_card_le_finrank
  simpa [Module.finrank_pi] using y

theorem ranks {H : Board k} {D : Board l}
    {P : Pivot.Z m k} {Q : Pivot.Z k m} {R : Pivot.Z n l} {S : Pivot.Z l n}
    {U : Pivot.Z m n} {V : Pivot.Z n m}
    (h : PositiveDelay.Signed A H P Q i) (g : PositiveDelay.Signed B D R S j)
    (w : PositiveDelay.Signed A B U V s) (a : H.det≠0) (c : D.det≠0) : k=l :=
  let e := sequence (sequence h.flip w) g
  le_antisymm (rank_le e.first a) (rank_le e.second c)

end Journey

end WilliamsSSE.Paper.Machine
end
