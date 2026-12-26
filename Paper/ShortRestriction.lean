import Paper.ShortTranslation

/-!
# Cyclic tables of an actual permutation commuting with translation
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Orbits
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

namespace ShortMap

def onWheel (p : ShortMap N A B) (i : Fin N) (x : Exact (i.val+1) A) : Exact (i.val+1) B :=
  (exactEquiv B _).symm ⟨(p.e (includePhase i x)).val,p.least (include_least i x)⟩

theorem evaluate (p : ShortMap N A B) (i : Fin N) (x : Exact (i.val+1) A) :
    includePhase i (p.onWheel i x) = p.e (includePhase i x) :=
  by
    have e := congrArg Subtype.val ((exactEquiv B (i.val+1)).apply_symm_apply
      ⟨(p.e (includePhase i x)).val,p.least (include_least i x)⟩)
    exact Subtype.ext e

theorem wheel_comm (p : ShortMap N A B) (i : Fin N) (x : Exact (i.val+1) A)
    (j : Fin (i.val+1)) :
    p.onWheel i ((wheel (i.val+1) A).move x j) =
      (wheel (i.val+1) B).move (p.onWheel i x) j := by
  apply include_inj i
  have h (m : ℕ) (A : Mat m m) (a : Exact (i.val+1) A) :
      includePhase i ((wheel (i.val+1) A).move a j) =
        translateShort (includePhase i a) j.val := by
    simpa only [Fin.cast_val_eq_self] using (include_move i a j.val)
  rw [evaluate,h,h,evaluate,commute]

def tables (p : ShortMap N A B) : Plan.Match N A B := fun i => {
    e := {
      toFun := p.onWheel i
      invFun := p.back.onWheel i
      left_inv x := by
        apply include_inj i
        rw [evaluate,evaluate]
        exact p.e.symm_apply_apply _
      right_inv y := by
        apply include_inj i
        rw [evaluate,evaluate]
        exact p.e.apply_symm_apply _ }
    comm := p.wheel_comm i }

theorem eval_table (p : ShortMap N A B) (i : Fin N) (x : Exact (i.val+1) A) :
    includePhase i ((p.tables i).e x) = p.e (includePhase i x) :=
  p.evaluate i x

end ShortMap

end WilliamsSSE.Paper.Conjugacy
end
