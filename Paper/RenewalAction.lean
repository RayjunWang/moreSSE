import Paper.RenewalColumns

/-! # Nonnegative representatives of polynomial operations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Renewal
open Williams WilliamsSSE.Bridge Polynomial Finset
variable {h k m d i : ℕ} {p : ℕ → ℕ} {f : Z}
open Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
variable {u v : Space f} {g : Fin m → Space f} {A U V : Mat m m} {a b : ℕ}


def times (u : Space f) : Space f →ₗ[Z] Space f where
  toFun x := u * x
  map_add' _ _ := mul_add _ _ _
  map_smul' a x := mul_left_comm u (red f a) x

theorem times_apply (u x : Space f) : times u x = u*x := rfl

theorem times_bij (p : u*v = 1) : Function.Bijective (times u) := by
  have z : Function.LeftInverse (times v) (times u) :=
    fun x => by rw [times_apply,times_apply,← mul_assoc,mul_comm v,p,one_mul]
  have w : Function.RightInverse (times v) (times u) :=
    fun x => by rw [times_apply,times_apply,← mul_assoc,p,one_mul]
  exact ⟨z.injective,w.surjective⟩

def Runs (A : Mat m m) (g : Fin m → Space f) (u : Space f) (a : ℕ) (U : Mat m m) :=
  A*U=U*A ∧ (X:Z)^a • Marks.cols g (cm (ints U)) = times u ∘ g

namespace Runs
theorem raise (s : Model (turn (ints A)) g) (h : Runs A g u a U) (k : ℕ) :
    Runs A g u (a+k) (A^k*U) := by
  constructor
  · rw [← Matrix.mul_assoc,← pow_succ',pow_succ,Matrix.mul_assoc,h.1,Matrix.mul_assoc]
  · rw [ints_mul,ints_pow,s.later,h.2]

theorem scale (h : Runs A g u a U) (v : Space f) :
    (X:Z)^a • Marks.cols (times v ∘ g) (cm (ints U)) = times (v*u) ∘ g := by
  rw [← cols_map]
  funext i
  change (X:Z)^a • times v _ = _
  rw [← map_smul]
  have e := congrFun h.2 i
  rw [Pi.smul_apply] at e
  rw [e]
  exact (mul_assoc v u (g i)).symm

theorem mul (h : Runs A g u a U) (t : Runs A g v b V) :
    Runs A g (u*v) (b+a) (U*V) := by
  constructor
  · rw [← Matrix.mul_assoc,h.1,Matrix.mul_assoc,t.1,Matrix.mul_assoc]
  · rw [ints_mul,cm_mul,cols_mul,pow_add,mul_smul,← cols_scaled,h.2,t.scale]

theorem add (h : Runs A g u a U) (t : Runs A g v a V) : Runs A g (u+v) a (U+V) := by
  constructor
  · rw [Matrix.mul_add,h.1,t.1,Matrix.add_mul]
  · have y : cm (ints (U+V)) = cm (ints U) + cm (ints V) := by
      ext i j
      simp [cm,ints_apply]
    rw [y,cols_add,smul_add,h.2,t.2]
    exact funext fun i => (add_mul u v (g i)).symm
end Runs

end WilliamsSSE.Paper.Renewal
end
