import Paper.OrbitRoots
import Paper.OrbitFactors

/-! # Factored Cayley–Hamilton recurrence for normalized scalar observations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset
variable {I J L : Type} [Fintype I] [Fintype J] [Fintype L]
  {d k m n r i j : ℕ} {a b z : ℂ}
  {V W : Matrix I I ℂ} {M P : Matrix I I ℤ}
  {x y : I → ℂ} {u v : J → ℂ}
open Polynomial
variable [DecidableEq I] {l r' : List ℂ} {f : ℕ → ℝ}

def observed (a : ℂ) (V : Matrix I I ℂ) (x y : I → ℂ) : Seq :=
  fun i => (a⁻¹)^i * (x ⬝ᵥ (V^i *ᵥ y))

def normalized (a : ℂ) (l : List ℂ) := l.map (fun b => b/a)

theorem observe_next (a b : ℂ) (V : Matrix I I ℂ) (x y : I → ℂ) :
    factor (b/a) (observed a V x y) =
      observed a V x (a⁻¹ • ((V-algebraMap ℂ _ b) *ᵥ y)) := by
  funext i
  simp only [observed,factor,pow_succ,Algebra.algebraMap_eq_smul_one,sub_mulVec,smul_mulVec,
    one_mulVec,mulVec_smul,mulVec_sub,← mulVec_mulVec,dotProduct_smul,dotProduct_sub,smul_eq_mul]
  rw [div_eq_mul_inv]
  ring

theorem applying (a : ℂ) (l : List ℂ) (V : Matrix I I ℂ) (x y : I → ℂ) :
    apply (normalized a l) (observed a V x y) =
      observed a V x ((a⁻¹)^l.length • (aeval V (factors l) *ᵥ y)) := by
  induction l with
  | nil => simp [normalized,apply,factors]
  | cons b l ih =>
    rw [show normalized a (b::l)=b/a::normalized a l by rfl,apply,front,ih,observe_next,
      show factors (b::l)=(X-C b)*factors l by simp [factors],map_mul,map_sub,aeval_X,aeval_C,
      List.length_cons,pow_succ',← mulVec_mulVec,mulVec_smul,smul_smul]

theorem cayley (a : ℂ) (V : Matrix I I ℂ) (x y : I → ℂ) :
    Kills (normalized a (eigenlist V)) (observed a V x y) := by
  intro i
  rw [applying,factorization,Matrix.aeval_self_charpoly]
  simp [observed]

end WilliamsSSE.Paper.Orbit
end
