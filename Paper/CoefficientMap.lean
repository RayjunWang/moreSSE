import Paper.CoefficientDiagram

/-! # The coefficient isomorphism and its action on all Dennis–Stein symbols -/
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

def iso (h : 0 < N) (a : 0 < q) : Additive (target h q) ≃+ Product N q :=
  diagram (reduceH h q) (pi N q) (onto_reduceH h q) (onto_pi N q) (fiber h a)

theorem formula (h : 0 < N) (a : 0 < q) (v : SG.Vector N) :
    iso h a (reduceH h q v) = pi N q v := diagram_eq .. 

theorem symbol {x y : RingAt N} (q : ℕ) (e : Permitted h x y) :
    (reduceH h q (digit h x y)).toMul.val =
      Symbols.ds (modOut N q x) (modOut N q y) (modOut N q (Residues.inv x y)) := by
  change push (modOut N q) (encode h (-digit h x y)).val = _
  rw [Residues.read e e.unit,Factorial.mapped]

theorem agree (h : 0 < N) {x y z w : RingAt N}
    (e : Permitted h x y) (u : Permitted h z w) (v : (q:RingAt N) ∣ z-x)
    (b : (q:RingAt N) ∣ w-y) :
    reduceH h q (digit h z w)=reduceH h q (digit h x y) := by
  apply Additive.toMul.injective
  apply Subtype.ext
  have j := mod_eq.mpr v
  have k := mod_eq.mpr b
  have l : modOut N q (Residues.inv z w) = modOut N q (Residues.inv x y) := by
    have g := congrArg (modOut N q) u.unit
    have r := congrArg (modOut N q) e.unit
    rw [map_mul,map_sub,map_one,map_mul,j,k] at g
    rw [map_mul,map_sub,map_one,map_mul] at r
    exact reverse_unique g r
  rw [symbol q u,symbol q e,j,k,l]

theorem exact_isomorphism (h : 0 < N) (a : 0 < q) :
    Function.Bijective (reduceH h q) ↔ common N ∣ q := by
  rw [← Residues.common_iff h]
  constructor
  · intro bij i x y z w e u v b
    exact congrFun (bij.1 (agree h e u v b)) i
  intro b
  refine ⟨?_,onto_reduceH h q⟩
  have k : vanish h q ≤ ⊥ := by
    apply all_vanish a
    intro j
    change digit _ _ _=0
    rw [← digit_zero h (tau N)]
    funext i
    apply b i (tau_good ..) (tau_good ..)
    · rw [sub_zero];exact dvd_mul_right _ _
    simp
  intro x y e
  rw [← sub_eq_zero]
  exact k (show x-y ∈ vanish h q from (test_zero h q _).mp
    (by rw [map_sub,e,sub_self]))

end WilliamsSSE.Paper.Coefficients
end
