import Paper.CentralBridge
import Paper.PartnerCriterion

/-! # Transfer, separation and realization when the self-character vanishes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
open Stationary
variable {U V B : Mat n n} {a : SG.Vector 2}

theorem Flat.transport (p : Flat A) (y : Rep A B) : Flat B := by
  intro x v h
  obtain ⟨a,ha⟩ := SG.exists_cost 2 y.lag
  obtain ⟨c,hc⟩ := SG.exists_cost 2 y.rev.lag
  have t := p (y.comp y.rev) _ (ha.add y.lag.left hc)
  have u := p (y.comp (x.comp y.rev)) _ (ha.add y.lag.left (h.add x.lag.left hc))
  rw [← add_assoc,add_comm a v,add_assoc,t,add_zero] at u
  exact u

theorem Flat.stabilizer (p : Flat A) (s : Sparse A) : Partners.stabilizer A 2=⊥ := by
  apply bot_unique
  intro v w
  obtain ⟨x,j,h,rfl⟩ := (Partners.denominator A 2 v).mp w
  rw [s.trivial,AddSubgroup.mem_bot] at h
  rw [AddSubgroup.mem_bot,h,p x _ (chosen_spec 2 x),zero_add]

theorem Flat.separates (p : Flat A) (s : Sparse A) (x : Rep A B)
    (h : SG.WordCost 2 A B x.U a) (v : a ≠ 0) : ¬SSE ⟨n,A⟩ ⟨n,B⟩ := by
  intro e
  let t := Rep.idRep A
  have w := Partners.price_sse 2 t x e
  rw [Partners.price_eq (x:=x) h,Partners.price,p t _ (chosen_spec 2 t),
    QuotientAddGroup.mk_zero,eq_comm,QuotientAddGroup.eq_zero_iff,
    p.stabilizer s,AddSubgroup.mem_bot] at w
  exact v w

def AllRealized (A : Mat n n) : Prop :=
  ∀ e : D A ≃ₗ[ℤ] D A, Ordered e → WordAction e

theorem Flat.realized (p : Flat A) (ha : PrimitiveGraph A) (t : SG.Tail A 2) :
    AllRealized A := by
  intro e h
  obtain ⟨u,v⟩ := h.representative
  obtain ⟨w,x⟩ := SG.exists_cost 2 u.lag
  rw [word_iff v,vector_criterion ha ha u.lag t w x,p u _ x]
  exact AddSubgroup.zero_mem _


end WilliamsSSE.Paper.Central
end

