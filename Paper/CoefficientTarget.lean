import Paper.CoefficientKernel
import Mathlib.Data.ZMod.Basic

/-! # The reduction map in the h-d coordinates -/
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
open scoped Fin.CommRing Fin.NatCast

def target (h : 0 < N) (q : ℕ) : Subgroup (St (ModRing N q)) where
  carrier := {z | RelativeMod h z}
  one_mem' := ⟨map_one _,map_one _⟩
  mul_mem' := by
    intro a b ha hb
    change RelativeMod h a at ha
    change RelativeMod h b at hb
    exact ⟨by rw [map_mul,ha.1,hb.1,one_mul],by rw [map_mul,ha.2,hb.2,one_mul]⟩
  inv_mem' := by
    intro a ha
    change RelativeMod h a at ha
    exact ⟨by rw [map_inv,ha.1,inv_one],by rw [map_inv,ha.2,inv_one]⟩

instance (h : 0 < N) (q : ℕ) : CommGroup (target h q) where
  __ := (inferInstance : Group (target h q))
  mul_comm x y := Subtype.ext ((kernel_central x.property.1 y.val).eq)

def reduceH (h : 0 < N) (q : ℕ) : SG.Vector N →+ Additive (target h q) where
  toFun v := Additive.ofMul ⟨push (modOut N q) (tag h (-v)),
    reduce_relative q (encode h (-v)).property⟩
  map_zero' := by
    apply Additive.toMul.injective
    apply Subtype.ext
    change push (modOut N q) (tag h (-0)) = 1
    rw [neg_zero,tag_zero,map_one]
  map_add' := by
    intro v w
    apply Additive.toMul.injective
    apply Subtype.ext
    change push (modOut N q) (tag h (-(v+w))) =
      push (modOut N q) (tag h (-v))*push (modOut N q) (tag h (-w))
    rw [neg_add,tag_add,map_mul]

theorem onto_reduceH (h : 0 < N) (q : ℕ) : Function.Surjective (reduceH h q) := by
  intro w
  obtain ⟨u,e,g⟩ := Coefficients.lift h w.toMul.property
  obtain ⟨v,t⟩ := Layers.onto h ⟨u,e⟩
  refine ⟨-v,Additive.toMul.injective (Subtype.ext ?_)⟩
  change push (modOut N q) (tag h (- -v)) = w.toMul.val
  rw [neg_neg,tag,t]
  exact g

theorem test_zero (h : 0 < N) (q : ℕ) (v : SG.Vector N) :
    reduceH h q v = 0 ↔ push (modOut N q) (tag h v)=1 := by
  rw [← Additive.toMul.injective.eq_iff,Subtype.ext_iff]
  change push (modOut N q) (tag h (-v))=1 ↔ _
  rw [tag_neg,map_inv,inv_eq_one]

end WilliamsSSE.Paper.Coefficients
end
