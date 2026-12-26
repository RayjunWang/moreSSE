import Paper.OrbitClock

/-! # The full binary shift with identity and with one time step -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat Chain)
open Matrix Components Stationary
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n N d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n}

namespace Binary

def F : Mat 1 1 := fun _ _ => 2

theorem primitive : PrimitiveGraph F :=
  ⟨inferInstance,1,by decide,fun _ _ => by rw [pow_one]; exact (by decide : (2:ℕ) ≠ 0)⟩

theorem all : SG.Tail F 2 := by
  intro k _ _
  exact double_loop (A:=F) 0 (le_refl 2) k (NeZero.pos k)

theorem fixed_count : Fintype.card (wheel 1 F).Base = 2 := by
  have e := Streams.trace_eq_sum F 1
  rw [pow_one,Nat.divisors_one,Finset.sum_singleton,Streams.exact_count,count_orbits,mul_one] at e
  simpa [F,Matrix.trace] using e.symm

theorem alternating_count : Fintype.card (wheel 2 F).Base = 1 := by
  have e := Streams.trace_eq_sum F 2
  have dt : Nat.divisors 2 = {1,2} := by decide
  have pt : trace (F^2) = 4 := by norm_num [pow_two,Matrix.trace,Matrix.mul_apply,F]
  rw [pt,dt,Finset.sum_pair (by decide : (1:ℕ)≠2),Streams.exact_count,Streams.exact_count,
    count_orbits,count_orbits,fixed_count] at e
  omega

def request (x y : (wheel 1 F).Base) : Self 2 F :=
  atPeriod (A:=F) (0:Fin 2) (Iso.arrange (Equiv.swap x y) (fun _ => 0))

theorem meaning (x y : (wheel 1 F).Base) :
    (request x y 0).perm = Equiv.swap x y ∧ request x y 1 = Iso.id (wheel 2 F) := by
  constructor
  · unfold request
    rw [at_main,Iso.origin_arrange]
  · exact at_other (by decide : (1:Fin 2) ≠ 0) _

theorem price {x y : (wheel 1 F).Base} (h : x ≠ y) :
    (SG.plan 2).value (request x y) = SG.rotation 2 2 1 := by
  refine (cost_at (A:=F) (0:Fin 2)
    (Iso.arrange (Equiv.swap x y) (fun _ => 0))).trans ?_
  change (Iso.arrange (Equiv.swap x y) (fun _ => (0 : Fin 1))).cost
    (SG.rotation 2 1) (SG.sign 2 1) = _
  rw [Iso.cost_arrange,Finset.sum_const_zero,map_zero,zero_add,
    swap_price _ (SG.twice _ _) h]
  rw [SG.link 2 1,SG.link 2 (1+1),SG.outside 2 4 (by decide),SG.beyond 2 4 (by decide)]
  simp only [AddMonoidHom.zero_apply,add_zero]
  rfl

theorem tick :
    (SG.plan 2).value (inspect 2 (clock F 1)) = SG.rotation 2 2 1 := by
  rw [clock_value,Fin.sum_univ_two]
  change SG.rotation 2 1 (Fintype.card (wheel 1 F).Base : Fin 1) +
    SG.rotation 2 2 (Fintype.card (wheel 2 F).Base : Fin 2) = _
  rw [Subsingleton.elim (Fintype.card (wheel 1 F).Base : Fin 1) 0,map_zero,zero_add,alternating_count,Nat.cast_one]

theorem nonzero : SG.rotation 2 2 1 ≠ 0 := by
  intro h
  have e := congrFun h (1:Fin 2)
  change (1:Fin 2) = 0 at e
  exact one_ne_zero e

theorem example_binary :
    ∃ x y : (wheel 1 F).Base, x ≠ y ∧
      (request x y 0).perm = Equiv.swap x y ∧ request x y 1 = Iso.id (wheel 2 F) ∧
      ¬ Induces (LinearEquiv.refl ℤ (D F)) (request x y) ∧
      Induces (equiv (action (tickRep F))) (request x y) := by
  have := Fintype.one_lt_card_iff_nontrivial.mp
    (show 1 < Fintype.card (wheel 1 F).Base by rw [fixed_count]; decide)
  obtain ⟨x,y,h⟩ := exists_pair_ne (wheel 1 F).Base
  exact ⟨x,y,h,(meaning x y).1,(meaning x y).2,
    fun q => nonzero ((price h).symm.trans (identity_obstruction q)),
    tick_action primitive all _ ((price h).trans tick.symm)⟩

end Binary

end WilliamsSSE.Paper.Decoration
end
