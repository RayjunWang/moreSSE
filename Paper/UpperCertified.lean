import Paper.UpperLift

/-! # A coordinate certificate independent of a particular stationary module -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}
variable {r : (I ⊕ J) ≃ K} {W : Matrix K K R}
  {P : Matrix I I Z} {Q : Matrix J J Z} {F : Matrix K K Z} {N : ℕ}
open Williams.Layer Layers
variable {M : Type} [AddCommGroup M] [Module Z M]
  {L D : Matrix I I Z} {L' D' : Matrix J J Z} {U V : Matrix K K Z}
  {a b c : SG.Vector N}

inductive Certified (hn : 0 < N) (P : Matrix I I Z) :
    Matrix I I Z → Matrix I I Z → SG.Vector N → Prop
  | ofPair {M : Type} [AddCommGroup M] [Module Z M] {x y : I → M}
      (q : Bridge.Pair P P x y) (h : P.det.coeff 0=1) {a : SG.Vector N}
      (w : ∀ {e : I ↪ ℕ} (t : Lifts e (N+1+(N+1)) P P x y),
        (encode hn (-a)).val =
          push (downgrade (show N ≤ N+1+(N+1) by omega)) (t.relative (by omega))) :
      Certified hn P q.L q.D a

theorem Certified.additive {hn : 0 < N} (f : Certified hn F U V c)
    (p : Certified hn P L D a) (q : Certified hn Q L' D' b)
    (h : Flags r F P Q) (u : Flags r U L L') (v : Flags r V D D') :
    c=a+b := by
  obtain ⟨x,i,xw⟩ := p
  obtain ⟨y,j,yw⟩ := q
  obtain ⟨z,_,zw⟩ := f
  obtain ⟨s,t,w,e⟩ := pair_lifts (by omega : 0 < N+1+(N+1)) x y z i j h u v
  apply neg_injective
  rw [neg_add]
  apply (encode_bijective hn).1
  rw [encode_add]
  apply Subtype.ext
  rw [Subgroup.coe_mul,zw s,xw t,yw w,e,map_mul]

end WilliamsSSE.Paper.Upper
end
