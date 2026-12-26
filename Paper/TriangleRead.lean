import Paper.TrianglePivot
import Paper.ScanExact

/-! # The two cyclic vectors in the actual Schur scan give the word ratio -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

open Scan Residues Layers
variable {N : ℕ} {h : 0 < N}

def seriesUnit (x : RingAt N) (e : aug h x=1) : (RingAt N)ˣ :=
  ⟨x,recip x,reciprocal e,(mul_comm _ _).trans (reciprocal e)⟩

theorem pivot_first (a d u : Rˣ) (b c : R)
    (e : (a:R)*d-b*c=↑(a*u*d)) : (1-(-b)*(c*↑(a*u*d)⁻¹))*(u:R)=1 := by
  have x := pivot_condition a d u b c e
  have w : -(b*↑d⁻¹)*((d:R)*(c*↑(a*u*d)⁻¹))=(-b)*(c*↑(a*u*d)⁻¹) := by
    rw [← mul_assoc,neg_mul,mul_assoc b,mul_comm (↑d⁻¹:R),vr,mul_one]
  rw [w] at x
  rw [x,mul_comm,vr]

theorem recorded (a d u : (RingAt N)ˣ) (b c : RingAt N)
    (f : aug h (a:RingAt N)=1) (g : aug h (b*c)=0) (w : aug h (d:RingAt N)=1)
    (e : (a:RingAt N)*d-b*c=↑(a*u*d)) :
    (encode h (-crossing h a b c d)).val =
      ds (-b) (c*↑(a*u*d)⁻¹) (u:RingAt N)*brace a (u*d) := by
  have m : aug h (det (a:RingAt N) b c d)=1 := by
    rw [det,map_sub,g,map_mul,f,w,mul_one,sub_zero]
  have n : Permitted h (-b) (c*recip (det (a:RingAt N) b c d)) := by
    rw [Permitted,← mul_assoc,show -b*c= -(b*c) by ring,map_mul,map_neg,g,neg_zero,zero_mul]
  have p : Permitted h (a:RingAt N) ((1-det (a:RingAt N) b c d*recip (a:RingAt N))*recip (a:RingAt N)) := by
    simp [Permitted,f,aug_recip f,m]
  have r : recip (det (a:RingAt N) b c d)=↑(a*u*d)⁻¹ :=
    reverse_unique (reciprocal m) (by rw [det,e,vr])
  have t : recip (a:RingAt N)=↑a⁻¹ := reverse_unique (reciprocal f) (vr a)
  have y : det (a:RingAt N) b c d * recip (a:RingAt N)=↑(u*d) := by
    rw [t,det,e,mul_assoc a,Units.val_mul,mul_right_comm,vr,one_mul]
  rw [r] at n
  rw [y,t] at p
  rw [crossing,r,y,t,neg_add,encode_add,Subgroup.coe_mul,Residues.read n (pivot_first a d u b c e),
    Residues.read p (show (1-(a:RingAt N)*((1-↑(u*d))*↑a⁻¹))*↑(u*d)⁻¹=1 by rw [to_factor,vr])]
  rfl

end WilliamsSSE.Paper.TriangleSymbol
end
