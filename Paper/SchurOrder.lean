import Paper.SchurOutside

/-! # The smaller complement and the internal two-pivot word -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

theorem double (M : Table (RingAt N)) (i j p q : ℕ) :
    eliminate (eliminate M p) q i j = M i j-LL M p q i*M p j-L M p q i*M q j := by
  rw [eliminate,LL,combine,L]
  change M i j-left M p i*M p j-left (eliminate M p) q i*(M q j-left M p q*M p j)=_
  ring

theorem Legal.order (g : Legal h M p q) :
    eliminate (eliminate M p) q=eliminate (eliminate M q) p := by
  funext i j
  rw [double,double,g.col_other,g.symm.col_other,sub_right_comm]

theorem diag_eq (g : aug h (M p p)=1) (a : (RingAt N)ˣ) (e : M p p=(a:RingAt N)) :
    diagWord M p k=tor p k a := by
  have t : recip (M p p)=↑a⁻¹ := reverse_unique (reciprocal g) (by rw [e,vr])
  rw [diagWord,t,e]
  rfl

theorem Legal.second_eq (g : Legal h M p q)
    (a z : (RingAt N)ˣ) (e : M p p=(a:RingAt N)) (f : delta M p q = ↑(a*z)) :
    eliminate M p q q=(z:RingAt N) := by
  have t : recip (M p p)=↑a⁻¹ := reverse_unique (reciprocal g.first) (by rw [e,vr])
  rw [g.next,t,f,Units.val_mul,mul_right_comm,vr,one_mul]

theorem Legal.inner_eq (g : Legal h M p q) (a z : (RingAt N)ˣ)
    (e : M p p=(a:RingAt N)) (f : delta M p q=↑(a*z)) :
    inner M p q k =
      root q p (M q p*↑a⁻¹) *
        (tor q k z * tor p k a * root p q (M p q*↑a⁻¹)) := by
  have t : recip (M p p)=↑a⁻¹ := reverse_unique (reciprocal g.first) (by rw [e,vr])
  rw [inner,diag_eq g.first a e,diag_eq g.remaining z (g.second_eq a z e f),
    left,right,t]

end WilliamsSSE.Paper.SchurLift
end
