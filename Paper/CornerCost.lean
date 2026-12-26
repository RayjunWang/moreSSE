import Paper.CornerProject

/-! # The geometric correction costs only a fixed number of bits per layer -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
variable {a b d ℓ α β γ : ℕ}

def layerBits (s α β a : ℕ) :=
  a + mulBits s α (mulBits s α a a + β + 1) 0 + 1

def seriesBits (s α β a j : ℕ) := a + j * layerBits s α β a

theorem correction_den (m : Forms.ProductBound o r) (g : Forms.Fits r α)
    (p : Arrow e f x) (q : Arrow f e y)
    (c : Den Λ o β β f) (u : Den Λ o a a x) (v : Den Λ o a a y) (j : ℕ) :
    let t := seriesBits s α β a j
    Den Λ o t t (correction x y j) := by
  induction j with
  | zero => simpa [seriesBits,correction] using v
  | succ j ih =>
    have eq : correction x y (j+1)=y-(y*x-f)*correction x y j := by
      rw [correction,sub_mul,(in_corner p q j).src]
      abel
    have w := v.sub ((((v.mul m g u).sub c)).mul m g ih)
    have d : seriesBits s α β a (j+1) =
        a + mulBits s α (mulBits s α a a + β + 1) (seriesBits s α β a j) + 1 := by
      unfold seriesBits layerBits mulBits
      rw [Nat.succ_mul]
      omega
    intro t
    rw [eq]
    unfold t;rw [d];exact w

end WilliamsSSE.Paper.Corner
end
