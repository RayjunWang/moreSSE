import Paper.SpectralPad

/-! # A stabilized lift of a matrix with a left inverse modulo the presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Spectral
open Williams WilliamsSSE.Bridge Polynomial Matrix Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Restriction.Truncation
open Williams.Layer Layers _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {M T : Type} [AddCommGroup M] [Module Z M] [AddCommGroup T] [Module Z T]
  {k c p n m N l : ℕ} {P Q L D : Matrix I I Z} {e : I ↪ ℕ}
  {a b : I → M} {u v : I → T}
variable {U E H : Matrix I I Z}

def lo (H : Matrix I I Z) := fromBlocks (1:Matrix I I Z) 0 H (1:Matrix I I Z)
def hi (U : Matrix I I Z) := fromBlocks (1:Matrix I I Z) U 0 (1:Matrix I I Z)

def right (U H : Matrix I I Z) := fromBlocks U 1 (H*U-1) H
def left (P U E H : Matrix I I Z) := fromBlocks U P E H

theorem four (U H : Matrix I I Z) :
    right U H = lo H * hi (1-U) * lo (-1) * hi 1 := by
  simp [right,lo,hi,fromBlocks_multiply,mul_add,sub_eq_add_neg]
  constructor <;> abel

theorem right_stable (U H : Matrix I I Z) : Elementary.StableWord (right U H) := by
  rw [four]
  exact Elementary.mul (Elementary.mul
    (Elementary.mul (Elementary.downBlock _) (Elementary.upBlock _))
    (Elementary.downBlock _)) (Elementary.upBlock _)

theorem right_det (U H : Matrix I I Z) : (right U H).det = 1 := by
  have a (u : Matrix I I Z) : (lo u).det=1 := by rw [lo,det_fromBlocks_zero₁₂,det_one,one_mul]
  have b (v : Matrix I I Z) : (hi v).det=1 := by rw [hi,det_fromBlocks_zero₂₁,det_one,one_mul]
  rw [four,det_mul,det_mul,det_mul,a,a,b,b,one_mul,one_mul,one_mul]

theorem equation (f : U*P=P*U) (g : E*P=H*U-1) :
    left P U E H * pad P = pad P * right U H := by
  simp [left,right,pad,fromBlocks_multiply,f,g]

theorem left_det (f : U*P=P*U) (g : E*P=H*U-1) (h : P.det.coeff 0=1) :
    (left P U E H).det = 1 := by
  have a : (pad P).det ≠ 0 := by
    rw [pad,det_fromBlocks_zero₂₁,det_one,mul_one]
    intro z
    rw [z,coeff_zero] at h
    exact zero_ne_one h
  have t := congrArg Matrix.det (equation f g)
  rw [det_mul,det_mul,right_det,mul_one] at t
  exact mul_right_cancel₀ a (t.trans (one_mul _).symm)

theorem left_stable (f : U*P=P*U) (g : E*P=H*U-1) (h : P.det.coeff 0=1)
    (p : Elementary.layer P 0=1) : Elementary.StableWord (left P U E H) := by
  apply Elementary.transfer (right_stable U H) (right_det U H) (left_det f g h)
  have e : Elementary.aug.mapMatrix (pad P)=1 := padded_based p
  have d := congrArg Elementary.aug.mapMatrix (equation f g)
  rw [map_mul,map_mul,e,Matrix.mul_one,Matrix.one_mul] at d
  exact d.symm

def blocks (f : U*P=P*U) (g : E*P=H*U-1) (h : P.det.coeff 0=1)
    (p : Elementary.layer P 0=1) (x : Model P b)
    {φ : M →ₗ[Z] M} (z : Marks.cols b U=φ ∘ b) :
    Bridge.Pair (pad P) (pad P) (φ ∘ ext b) (ext b) where
  L := left P U E H
  D := right U H
  eqn := equation f g
  det := left_det f g h
  det' := right_det _ _
  act := ext_action x z
  left := left_stable f g h p
  right := right_stable _ _

end WilliamsSSE.Paper.Spectral
end
