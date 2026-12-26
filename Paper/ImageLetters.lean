import Paper.ImageLiteralSize

/-! # An explicit list with a specified integral product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

open Fast Fast.Route
open WilliamsSSE.Signed (Chain)
open ShortLag (digits)
open Machine.Binary
open Finset
variable {F : Z m m} {G : Z n n} {X : Z m n} {w : List Letter}

/-- The product records the first rectangle in each actual letter.
Only forward steps are needed. -/
inductive Written : ∀ {m n : ℕ}, Z m m → Z n n → Z m n → List Letter → Prop
  | empty {m : ℕ} (F : Z m m) : Written F F 1 []
  | step {m n : ℕ} (R : Z m n) (S : Z n m) :
      Written (R*S) (S*R) R [⟨m,n,R,S,false⟩]
  | join {m n k : ℕ} {F : Z m m} {G : Z n n} {T : Z k k}
      {X : Z m n} {Y : Z n k} {v w : List Letter} :
      Written F G X v → Written G T Y w → Written F T (X*Y) (v++w)

theorem Written.runs (p : Written F G X w) : Runs F G w := by
  induction p with
  | empty => exact .empty _
  | step => exact .fwd _ _ (.empty _)
  | join _ _ u v => exact Stair.append_runs u v

theorem Written.charged (p : Written F G X w) (N : ℕ) :
    Chain (SG.rule N) F G X (fees N w) := by
  induction p with
  | empty => exact .nil _
  | step R S =>
    simpa [fees,Letter.fee]
      using Chain.step (s:=SG.rule N) (P:=R) (Q:=S) rfl rfl
  | join _ _ u v => simpa [fees] using u.join v

end WilliamsSSE.Paper.ImageBasis
end
