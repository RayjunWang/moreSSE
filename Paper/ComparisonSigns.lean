import Paper.ComparisonRecurrent

/-! # The sign of a product is unchanged by the interchange -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}
  {q k m n p l : ℕ} {g : I → ℕ} {X Y Z U V W : Matrix I I ℤ}
  {B C : Matrix I I ℕ}
variable {P : Type} [PartialOrder P] [DecidableEq P] {r : I → P}

omit [DecidableEq P] in
theorem support (a : Linear.Frame A r q) (p : Allowed r r X) : Under A q X := by
  intro i j t
  have h := a.fills.pos i j (by by_contra n;exact t (p i j n))
  rw [← ints_pow] at h
  exact fun e => h.ne' (by simp [ints,e])

omit [DecidableEq P] in
theorem self_move (a : Linear.Frame A r q) (x : endos A r q) : Move A q x.val := by
  obtain ⟨y,k,p⟩ := dual x
  exact ⟨support a p.along,_,k,p.lag,support a p.across⟩

theorem multiplicative (a : Linear.Frame A r q) (x y : endos A r q) :
    Linear.sign a (x*y)=fun i => Linear.sign a x i * Linear.sign a y i := by
  obtain ⟨_,_,h⟩ := dual x
  obtain ⟨_,_,k⟩ := dual y
  exact Signature.unique a.onto a.onto a.fills (sign_spec a (x*y))
    (Signature.comp a.onto a.fills.supp a.fills.supp h.along k.along h.raised.forward
      (sign_spec _ _) (sign_spec _ _))

theorem same_code (a : Linear.Frame A r q) (z x y : endos A r q) :
    Linear.code a (z*x*y)=Linear.code a (z*y*x) := by
  funext i
  unfold Linear.code
  simp only [multiplicative]
  rw [mul_right_comm]

omit [DecidableEq P] in
theorem interchange (a : Linear.Frame A r q) (z x y u : endos A r q)
    (s : Linear.Pair A A r r q (z*y*x).val u.val k) :
    Switch A q ((z*x*y).val*u.val) :=
  ⟨_,_,_,_,k,self_move a z,self_move a x,self_move a y,self_move a u,s.lag.first,rfl⟩

end WilliamsSSE.Paper.Comparison
end
