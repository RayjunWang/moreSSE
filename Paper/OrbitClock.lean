import Paper.Prescribed
import Paper.Periods

/-! # Cost of one time step on every finite orbit table -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.PositiveDelay WilliamsSSE.Periods WilliamsSSE.Orbits
open WilliamsSSE.Signed (Mat Chain)
open Matrix Components Stationary
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n N d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n}


theorem clock_cost_at (A : Mat m m) (i : Fin N) :
    (inspect N (clock A 1) i).cost (SG.rotation N (i.val+1)) (SG.sign N (i.val+1)) =
      SG.rotation N (i.val+1) (Fintype.card (W A i).Base : Fin (i.val+1)) := by
  let f := inspect N (clock A 1) i
  have r (x : Exact (i.val+1) A) : f.e x = (W A i).move x 1 := by
    apply Subtype.ext
    change turn x.val ((1:ℤ) : Fin (i.val+1)) = turn x.val 1
    rw [Int.cast_one]
  have p : f.perm = Equiv.refl _ := by
    apply Equiv.ext
    intro x
    change (W A i).origin (f.e x.val) = x
    rw [r,Wheel.origin_move,Wheel.origin_base]
  have z (x : (W A i).Base) : f.displacement x = 1 := by
    change (W A i).phase (f.e x.val) = 1
    rw [r,Wheel.phase_move,Wheel.phase_base,zero_add]
  have b : Orbits.sign (SG.sign N (i.val+1)) (Equiv.refl (W A i).Base) = 0 :=
    sign_ordered _ strictMono_id
  change SG.rotation N (i.val+1) f.index + Orbits.sign _ f.perm = _
  rw [p,b,
    add_zero,Iso.index]
  simp only [z,Finset.sum_const,Finset.card_univ,nsmul_one]

theorem clock_value (N : ℕ) (A : Mat m m) :
    (SG.plan N).value (inspect N (clock A 1)) =
      ∑ i : Fin N, SG.rotation N (i.val+1) (Fintype.card (W A i).Base : Fin (i.val+1)) :=
  Finset.sum_congr rfl (fun i _ => clock_cost_at A i)

theorem identity_obstruction {p : Self N A}
    (h : Induces (LinearEquiv.refl ℤ (D A)) p) :
    (SG.plan N).value p = 0 := by
  obtain ⟨a,U,u,w,t,rfl⟩ := h
  have g := (Raw.zero A).delayed.vector N ((Rep.idRep A).models)
  have r : (Rep.idRep A).linear = LinearMap.id := linear_id A
  rw [r] at g
  exact (vector_unique (w.vector N t) g).trans (price_zero _ _)

def tickRep (A : Mat m m) : Rep A A :=
  ⟨A,1,1,0,by constructor <;> simp⟩

theorem tick_action (ha : PrimitiveGraph A) (ta : SG.Tail A N)
    (p : Self N A) (h : (SG.plan N).value p = (SG.plan N).value (inspect N (clock A 1))) :
    Induces (equiv (action (tickRep A))) p := by
  exact correct ha ta p h (Raw.tick A).delayed (tickRep A).models

end WilliamsSSE.Paper.Decoration
end
