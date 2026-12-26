import Paper.XiOperator

/-! # The complementary integral operator from the determinant -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}
open Matrix
variable {C D : Matrix ι ι R}

def integral_matrix {r s : R} (h : C.det*s=r^k) : System (ι → R) k where
  A := clock ι r
  U := operator C
  V := operator (s • C.adjugate)
  comm := clock_comm _ _
  rev := clock_comm _ _
  left := by
    rw [← operator_mul,Matrix.smul_mul,Matrix.adjugate_mul,smul_smul,mul_comm s,h,clock_pow]
    rfl
  right := by
    rw [← operator_mul,Matrix.mul_smul,Matrix.mul_adjugate,smul_smul,mul_comm s,h,clock_pow]
    rfl

variable [NumberField K] {X Y : Matrix ι ι (𝓞 K)}

def evaluate (N : ℕ) (a : 𝓞 K) (X : Matrix ι ι (𝓞 K)) : SG.Vector N :=
  theta N (clock ι a) (operator X)

theorem evaluate_one (a : 𝓞 K) (N : ℕ) : evaluate N a (1 : Matrix ι ι (𝓞 K))=0 := by
  rw [evaluate,operator_one,theta_one]

theorem evaluate_mul (N : ℕ) (h : X.det*b=a^k) (p : Y.det*c=a^m) :
    evaluate N a (X*Y) = evaluate N a X + evaluate N a Y := by
  rw [evaluate,operator_mul]
  exact theta_mul N (integral_matrix h).comm (integral_matrix h).left
    (integral_matrix p).comm (integral_matrix p).left

def Reflects (N : ℕ) (a : 𝓞 K) (X : Matrix ι ι (𝓞 K)) :=
  (∃ k : ℕ, ∃ b, X.det*b=a^k) ∧
    evaluate N a X = xi N (a:K) (X.det:K)

omit [NumberField K] in
theorem integral_allowed (z : (a:K)≠0) (t : b*c=a^k) : Allowed (a:K) (b:K) := by
  have u : (b:K)*(c:K)=(a:K)^k := by
    change algebraMap (𝓞 K) K b * algebraMap (𝓞 K) K c=(algebraMap (𝓞 K) K a)^k
    rw [← map_mul,t,map_pow]
  exact ⟨_,integral_clears z u a.2 b.2 c.2⟩

theorem Reflects.mul (hn : 0<N) (z : (a:K)≠0) (p : Reflects N a X) (q : Reflects N a Y) :
    Reflects N a (X*Y) := by
  obtain ⟨⟨k,b,h⟩,u⟩ := p
  obtain ⟨⟨m,c,t⟩,v⟩ := q
  refine ⟨⟨k+m,b*c,by rw [det_mul,mul_mul_mul_comm,h,t,pow_add]⟩,?_⟩
  rw [evaluate_mul N h t,u,v,det_mul,RingOfIntegers.coe_eq_algebraMap (X.det*Y.det),map_mul]
  exact (xi_mul hn a.2 (integral_allowed z h) (integral_allowed z t)).symm

end WilliamsSSE.Paper.LatticeCharacter
end
