import Paper.ShortRestriction

/-!
# Every compatible family of tables gives precisely one periodic bijection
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

theorem ext {p q : ShortMap N A B} (h : ∀ x, p.e x = q.e x) : p = q := by
  have e : p.e = q.e := Equiv.ext h
  cases p
  cases q
  congr

theorem table_inj : Function.Injective (@tables m n N A B) := by
  intro p q h
  apply ext
  intro x
  obtain ⟨i,a,rfl⟩ := has_phase x
  rw [← eval_table,← eval_table,h]

def combine (p : Plan.Match N A B) : ShortPaths N A ≃ ShortPaths N B :=
  ((assemblePhases N A).symm.trans (Equiv.sigmaCongrRight (fun i => (p i).e))).trans
    (assemblePhases N B)

theorem combine_eval (p : Plan.Match N A B) (i : Fin N) (x : Exact (i.val+1) A) :
    combine p (includePhase i x) = includePhase i ((p i).e x) := by
  change combine p ((assemblePhases N A) ⟨i,x⟩) = _
  unfold combine
  rw [Equiv.trans_apply,Equiv.trans_apply,Equiv.symm_apply_apply]
  rfl

def join (p : Plan.Match N A B) : ShortMap N A B where
  e := combine p
  comm x := by
    obtain ⟨i,y,rfl⟩ := has_phase x
    rw [← include_move,combine_eval,combine_eval,(p i).comm,include_move]

theorem tables_ext {p q : Plan.Match N A B}
    (h : ∀ (i : Fin N) x, (p i).e x = (q i).e x) : p = q := by
  funext i
  have e : (p i).e = (q i).e := Equiv.ext (h i)
  generalize p i = u at e ⊢
  generalize q i = v at e ⊢
  cases u
  cases v
  congr

theorem tables_join (p : Plan.Match N A B) : (join p).tables = p := by
  apply tables_ext
  intro i x
  apply include_inj i
  rw [eval_table]
  exact combine_eval p i x

def matchEquiv (N : ℕ) (A : Mat m m) (B : Mat n n) :
    ShortMap N A B ≃ Plan.Match N A B where
  toFun := tables
  invFun := join
  left_inv _ := table_inj (tables_join _)
  right_inv := tables_join

end ShortMap

end WilliamsSSE.Paper.Conjugacy
end
