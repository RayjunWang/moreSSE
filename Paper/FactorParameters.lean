import Paper.FactorSize
import Paper.SaturationParam

/-! # Truncation of the ten parameters used in the representative -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)

def cost (N : ℕ) := 2*(N*N)+(N+1)*(2*(N*N)+1)+1

def x := clip (N-1) (code a)
def f := 1-x a * X
def invF := clip N (geometric (x a * X) (N+1))
def p := clip N (x a * invF a)
def q := clip N (X * invF a)

theorem x_low (h : 0 < N) : reduce N (x a) = reduce N (code a) := by
  cases N with
  | zero => omega
  | succ n => exact clip_low n _

theorem x_price (h : 0 < N) : price N (x a) = (Layers.encode h a).val := by
  rw [← label h a]
  unfold price read
  rw [x_low _ h]

theorem invF_low : reduce (N+1) (invF a) = read (N+1) (x a) := by
  rw [invF,clip_low,Saturation.Parameter.geometric_map,map_mul]
  rfl

theorem p_low : reduce (N+1) (p a) = reduce (N+1) (x a) * read (N+1) (x a) := by
  rw [p,clip_low,map_mul,invF_low]

theorem q_low : reduce (N+1) (q a) = tau (N+1) * read (N+1) (x a) := by
  rw [q,clip_low,map_mul,invF_low]
  rfl

theorem x_small : Small (2*(N*N)) (x a) := (Small.coded a).cut _

theorem invF_small : Small ((N+1)*(2*(N*N)+1)) (invF a) :=
  (((x_small a).mul Small.variableX).geometric_size _).cut _

theorem p_size : Small (cost N) (p a) :=
  (((x_small a).mul (invF_small a)).cut _).bigger (by unfold cost; omega)

theorem q_size : Small (cost N) (q a) :=
  ((Small.variableX.mul (invF_small a)).cut _).bigger (by unfold cost; omega)

theorem invF_size : Small (cost N) (invF a) :=
  (invF_small a).bigger (by unfold cost; omega)

theorem x_size : Small (cost N) (x a) :=
  (x_small a).bigger (by unfold cost; omega)

theorem f_size : Small (cost N) (f a) :=
  (x_small a).factor.bigger (by unfold cost; omega)

theorem f_degree (h : 0 < N) : (f a).natDegree ≤ N := by
  apply natDegree_sub_le _ _ |>.trans
  rw [max_le_iff,natDegree_one]
  refine ⟨Nat.zero_le _,natDegree_mul_le.trans ?_⟩
  have t : (x a).natDegree ≤ N-1 := clip_degree _ _
  rw [natDegree_X]
  omega

end WilliamsSSE.Paper.Factorial
end
