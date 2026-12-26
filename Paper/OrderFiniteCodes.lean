import Paper.OrderCodes
import Paper.OrderDenominators
import Paper.FormsList

/-! # Computing a list independent of the target group -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.OrderLocalization
open Matrix

abbrev Vec (n : ℕ) := Fin n → ℚ
abbrev Rect (s n : ℕ) := Matrix (Fin s) (Fin n) ℚ
variable {s n : ℕ}

def ratVec (k : Fin s → ℤ) : Vec s := fun i => k i

def deviations (B : ℕ) (P : Rect n s) : List (Vec s) :=
  ((Forms.rows (Forms.entries B) s).map ratVec).filter (fun v => decide (P *ᵥ v = 0))

def exponent (x : Vec n) := n * Nat.clog 2 (denom x)

def liftCode (Y : Rect s s) (S : Rect s n) (Z : Rect n n) (x : Vec n) : Vec s :=
  let k := exponent x
  Y^k *ᵥ (S *ᵥ (Z^k *ᵥ x))

def finiteCodes (B : ℕ) (e : Vec s) (P : Rect n s)
    (Y : Rect s s) (S : Rect s n) (Z : Rect n n) (L : List (Vec n)) : List (Vec s) :=
  ((deviations B P).map (e+·)) ++ (L.map (liftCode Y S Z))

end WilliamsSSE.Paper.OrderLocalization
