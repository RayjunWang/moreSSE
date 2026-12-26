import Paper.SignedLag

/-! # Signed intertwiners on the indicated levels of the direct limit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
variable {m n a b r t k l i j : ℕ} {A : Mat m m} {B : Mat n n}
  {X : ZMat m n} {Y : ZMat n m} {e : D B ≃ₗ[ℤ] D A}

def integerMap (a : ℕ) (h : ints A*X=X*ints B) : D B →ₗ[ℤ] D A :=
  Module.DirectLimit.lift ℤ ℕ _ (bond B)
    (fun i => (atLevel A (i+a)).comp (toLin' X)) (by
      intro i j hij x
      simp only [bond,LinearMap.comp_apply,toLin'_apply,mulVec_mulVec,ints_pow]
      have f := raise_to (A:=A) (i+a) (j+a) (by omega) (X *ᵥ x)
      rw [Nat.add_sub_add_right,mulVec_mulVec,ints_pow,intertwine h] at f
      exact f)

theorem integer_describes (a : ℕ) (h : ints A*X=X*ints B) :
    Describes (integerMap a h) X a := fun _ _ => Module.DirectLimit.lift_of _ _ _

theorem integer_time (a : ℕ) (h : ints A*X=X*ints B) (z : D B) :
    integerMap a h (time B z) = time A (integerMap a h z) := by
  obtain ⟨i,x,rfl⟩ := represent z
  rw [time_at,integer_describes,integer_describes,time_at,Nat.add_right_comm]

def Prescribed (A : Mat m m) (B : Mat n n) (X : ZMat m n) :=
  ints A*X=X*ints B ∧ ∃ e : D B ≃ₗ[ℤ] D A, StationaryIso e ∧ Describes e.toLinearMap X 0

theorem from_lag (g : PositiveDelay.Signed (ints A) (ints B) X Y k) :
    Prescribed A B X := by
  have f := integer_describes 0 g.forward
  have r := integer_describes k g.reverse
  have l := f.comp r
  have t := r.comp f
  rw [g.first,Nat.zero_add] at l
  rw [g.second,Nat.add_zero] at t
  let e : D B ≃ₗ[ℤ] D A := LinearEquiv.ofLinearMap (integerMap 0 g.forward) (integerMap k g.reverse)
    (l.unique (Describes.id A k)) (t.unique (Describes.id B k))
  exact ⟨g.forward,e,integer_time 0 g.forward,f⟩

end WilliamsSSE.Paper.Stationary
end
