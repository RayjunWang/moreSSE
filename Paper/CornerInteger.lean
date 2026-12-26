import Paper.CornerReadArrow

/-! # An integral signed pair at any sufficiently large common delay -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}
open Williams.PositiveDelay WilliamsSSE.Filtered
variable {J : Type} [Fintype J] [DecidableEq J] {A : Matrix J J ℕ}
  {ψ : E →ₗ[ℚ] Matrix J J ℚ} {η θ q c : ℕ}
  {R : Subring (Matrix J J ℤ)} {T U V X Y : R}

theorem integral_pair (a : Observation Λ o A ψ η θ) (w : Clock Λ z A ψ T q c)
    (u : Mark ψ T c e U) (v : Mark ψ T c f V)
    {p : Pair Λ z e f} (d : Cleared Λ z k p.forward p.back) (h : c+k ≤ n) :
    ∃ X Y, Reads ψ T n p.forward X ∧ Reads ψ T n p.back Y ∧ Cross T U V X Y (n+n) := by
  obtain ⟨X,i⟩ := w.read d.1 h
  obtain ⟨Y,j⟩ := w.read d.2 h
  refine ⟨X,Y,i,j,i.arrow a u v p.src,j.arrow a v u p.dst,?_,?_⟩
  · have t := i.product a w j
    rw [p.left] at t
    exact t.unique (u.power (by omega))
  have t := j.product a w i
  rw [p.right] at t
  exact t.unique (v.power (by omega))

def sizeTime (c k j : ℕ) := c+k+j+1

theorem natural_pair (a : Observation Λ o A ψ η θ) (w : Clock Λ z A ψ T q c)
    (u : Mark ψ T c e U) (v : Mark ψ T c f V) (pq : 0<q)
    {p : Pair Λ z e f} (d : Cleared Λ z k p.forward p.back) (l : Both A ψ j p) :
    let n := sizeTime c k j
    ∃ X Y, Reads ψ T n p.forward X ∧ Reads ψ T n p.back Y ∧ Cross T U V X Y (n+n) ∧
      Good X.val ∧ Good Y.val := by
  intro n
  obtain ⟨X,Y,i,r,t⟩ := integral_pair a w u v d (show c+k≤n by unfold n sizeTime;omega)
  have y : j≤q*n := (show j≤n by unfold n sizeTime;omega).trans (Nat.le_mul_of_pos_left n pq)
  exact ⟨X,Y,i,r,t,i.good w l.1 y,r.good w l.2 y⟩

end WilliamsSSE.Paper.Corner
end
