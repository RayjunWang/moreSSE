import Paper.PartnerCore
import Paper.Stationary

/-! # The set of all strong classes in a shift equivalence class -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Partners
open Williams Williams.Components Signed Actions SG Growth Colours

abbrev Partner (A : Square) := {B : Square // ShiftEquivalent A B}

def strong (A : Square) : Setoid (Partner A) where
  r B C := SSE B.val C.val
  iseqv := ⟨fun _ => .refl,fun h => back h,fun h q => Relation.ReflTransGen.trans h q⟩

abbrev Classes (A : Square) := Quotient (strong A)

variable {A B : Square}

def point (x : Partner A) : Classes A := Quotient.mk _ x

theorem point_eq {x y : Partner A} : point x = point y ↔ SSE x.val y.val :=
  Quotient.eq

theorem point_out (x : Classes A) : point x.out = x := Quotient.out_eq x

theorem out_eq {x y : Classes A} (h : SSE x.out.val y.out.val) : x = y :=
  (point_out x).symm.trans ((point_eq.mpr h).trans (point_out y))

def assign (h : ShiftEquivalent A B) : Stationary.Rep A.2 B.2 := by
  exact Classical.choice (show Nonempty (Stationary.Rep A.2 B.2) from by
    obtain ⟨k,U,V,_,t⟩ := (shift_iff A B).mp h
    exact ⟨⟨U,V,k,0,t⟩⟩)

theorem is_partner (z : Stationary.Rep A.2 B.2) : ShiftEquivalent A B :=
  (shift_iff A B).mpr ⟨_,_,_,Nat.add_pos_left Nat.one_pos z.k,z.lag.delay 1⟩

def recurrent (x : Partner A) : Partner A :=
  ⟨(trim x.val).graph,join x.property (sse_implies_shiftEquivalent _ _ (trim x.val).path)⟩

theorem at_core (x : Partner A) : SSE x.val (recurrent x).val := (trim x.val).path

theorem live (x : Partner A) : Recurrent (recurrent x).val.2 := (trim x.val).live

theorem sse_cores {x y : Partner A} (h : SSE (recurrent x).val (recurrent y).val) :
    SSE x.val y.val :=
  (at_core x).trans (h.trans (back (at_core y)))

end WilliamsSSE.Paper.Partners
end
