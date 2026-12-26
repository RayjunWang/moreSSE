import Paper.CoefficientStep

/-! # Coordinates of the generator killed at a single coefficient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}
open Residues
variable {v w : SG.Vector N}

def tag (h : 0 < N) (v : SG.Vector N) := (encode h v).val

theorem tag_zero (h : 0 < N) : tag h 0=1 := by rw [tag,encode_zero];rfl

theorem tag_add (h : 0 < N) (v w : SG.Vector N) : tag h (v+w) = tag h v*tag h w :=
  congrArg Subtype.val (encode_add h v w)

theorem tag_neg (h : 0 < N) (v : SG.Vector N) : tag h (-v)=(tag h v)⁻¹ :=
  congrArg Subtype.val (encode_neg h v)

theorem tag_sub (h : 0 < N) (v w : SG.Vector N) :
    tag h (v-w)=tag h v*(tag h w)⁻¹ := by rw [sub_eq_add_neg,tag_add,tag_neg]

theorem tag_zsmul (h : 0 < N) (v : SG.Vector N) (k : ℤ) :
    tag h (k • v) = (tag h v)^k := by
  have a := map_zpow (coordinates h) (Multiplicative.ofAdd v) k
  exact congrArg Subtype.val a

theorem tag_injective (h : 0 < N) : Function.Injective (tag h) :=
  fun _ _ e => (encode_bijective h).1 (Subtype.ext e)

theorem tag_digit (h : 0 < N) (x : RingAt N) :
    tag h (digit h x (tau N)) = (Symbols.ds x (tau N) (Residues.inv x (tau N)))⁻¹ := by
  have e := Residues.read (tau_good h x) (tau_good h x).unit
  change tag h (-digit h x (tau N)) = _ at e
  rw [tag_neg] at e
  rw [← e,inv_inv]

theorem price (h : 0 < N) (q i : ℕ) :
    push (out N q (i+1)) (tag h (digit h (relator N q i) (tau N))) =
      Williams.Layer.top (eta N q i) (varT N q i) := by
  have e := congrArg (out N q (i+1)) (tau_good h (relator N q i)).unit
  rw [map_mul,map_sub,map_one,map_mul] at e
  change (1-eta N q i*varT N q i)*_ = 1 at e
  rw [cut_kill,sub_zero,one_mul] at e
  have w : varT N q i*eta N q i=0 := by rw [mul_comm,cut_kill]
  have v := Symbols.sign (show (1-varT N q i*eta N q i)*1=1 by rw [w];simp)
  rw [tag_digit,map_inv,Factorial.mapped,e,← at_top w]
  exact v.symm

end WilliamsSSE.Paper.Coefficients
end
