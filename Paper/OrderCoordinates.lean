import Paper.OrderFiniteCodes
import Paper.OrderFiniteList

/-! # Coordinates in an integral basis and their use in lists -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.OrderLocalization
open Corner Module Matrix
variable {E F : Type} [Ring E] [Ring F] [Algebra ℚ E] [Algebra ℚ F]
  {Λ : Subring E} {Ω : Subring F} {z : E}
  {π : E →ₐ[ℚ] F} {h s n m r d B H : ℕ} {a : Central Λ z} {b : Central Ω (π z)}
  {o : Basis (Fin s) ℚ E} {c : Basis (Fin n) ℚ F} {I : Ideal E}

def vec (o : Basis (Fin s) ℚ E) (x : E) : Vec s := o.repr x
def enc (o : Basis (Fin s) ℚ E) (u : (ringAt a)ˣ) := vec o u.val.val

theorem vec_inj (o : Basis (Fin s) ℚ E) : Function.Injective (vec o) :=
  o.equivFun.injective

theorem enc_inj (a : Central Λ z) (o : Basis (Fin s) ℚ E) :
    Function.Injective (enc (a:=a) o) :=
  fun _ _ e => Units.ext (Subtype.ext (vec_inj o e))

theorem vec_add (o : Basis (Fin s) ℚ E) (x y : E) :
    vec o (x+y)=vec o x + vec o y :=
  o.equivFun.map_add _ _

theorem vec_zero (o : Basis (Fin s) ℚ E) : vec o 0=0 := o.equivFun.map_zero

def lin (o : Basis (Fin s) ℚ E) (c : Basis (Fin n) ℚ F) (f : E →ₗ[ℚ] F) : Rect n s :=
  LinearMap.toMatrix o c f

theorem lin_vec (o : Basis (Fin s) ℚ E) (c : Basis (Fin n) ℚ F) (f : E →ₗ[ℚ] F) (x : E) :
    lin o c f *ᵥ vec o x = vec c (f x) :=
  LinearMap.toMatrix_mulVec_repr o c f x

def left (o : Basis (Fin s) ℚ E) (y : E) := lin o o (Algebra.lmul ℚ E y)

theorem left_pow (o : Basis (Fin s) ℚ E) (y x : E) (k : ℕ) :
    left o y ^ k *ᵥ vec o x = vec o (y^k*x) := by
  induction k with
  | zero => rw [pow_zero,pow_zero,one_mulVec,one_mul]
  | succ k ih =>
    rw [pow_succ',← mulVec_mulVec,ih,pow_succ',mul_assoc]
    exact lin_vec ..

end WilliamsSSE.Paper.OrderLocalization
end
