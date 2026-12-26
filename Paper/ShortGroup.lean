import Paper.ShortAssembly

/-!
# Composition of the tables induced by periodic bijections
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

def thenMap (p : ShortMap N A B) (q : ShortMap N B C) : ShortMap N A C where
  e := p.e.trans q.e
  comm x := by rw [Equiv.trans_apply,Equiv.trans_apply,p.comm,q.comm]

theorem tables_comp (p : ShortMap N A B) (q : ShortMap N B C) :
    (p.thenMap q).tables = fun i => (p.tables i).comp (q.tables i) := by
  apply tables_ext
  intro i x
  apply include_inj i
  change includePhase i (((p.thenMap q).tables i).e x) =
    includePhase i ((q.tables i).e ((p.tables i).e x))
  rw [eval_table,eval_table,eval_table]
  rfl

theorem tables_back (p : ShortMap N A B) :
    p.back.tables = fun i => (p.tables i).symm := by
  apply tables_ext
  intro i x
  apply (p.tables i).e.injective
  change (p.tables i).e ((p.back.tables i).e x) = (p.tables i).e ((p.tables i).e.symm x)
  rw [Equiv.apply_symm_apply]
  apply include_inj i
  rw [eval_table,eval_table]
  exact p.e.apply_symm_apply _

end ShortMap

end WilliamsSSE.Paper.Conjugacy
end
