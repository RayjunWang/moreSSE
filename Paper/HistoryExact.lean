import Paper.HistoryBuffer

/-!
# Exact contents of the view on every real or simulated tape
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

variable (V : Plan p A) (P : Public p) (G : Generator p)
variable (r : B) (a : A)

theorem real (x : Share p) (j : ℕ) (t : Fin j → Coins p) :
    ∃ l : List (Row p A), l.length = j ∧
      (collect V).interact P G x j t (a,[]) = (V.interact P G x j t a,l) ∧
      (recorded V B j).interact P G x j t (a,image j r []) =
        (V.interact P G x j t a,image j r l) := by
  have e : V.interact P G x j t a = ((collect V).interact P G x j t (a,[])).1 :=
    (forget V _).interact P G x j t (a,[])
  refine ⟨_,real_length P G V x j t a,?_,?_⟩
  · rw [e]
  · exact ((records V j r).interact P G x j t (a,[])).trans
      (Prod.ext e.symm rfl)

theorem failure (c j : ℕ) (t : Fin j → Batch p c) :
    (recorded V B j).learn P G c j t (a,image j r []) = none ↔
      V.learn P G c j t a = none := by
  have h := (forget V (push (B:=B) (j:=j))).learn P G c j t (a,image j r [])
  change V.learn P G c j t a = ((recorded V B j).learn P G c j t (a,image j r [])).map
    Prod.fst at h
  rw [h,Option.map_eq_none_iff]

theorem success (c j : ℕ) (t : Fin j → Batch p c) (b : A)
    (u : V.learn P G c j t a = some b) :
    ∃ l : List (Row p A), l.length = j ∧
      (collect V).learn P G c j t (a,[]) = some (b,l) ∧
      (recorded V B j).learn P G c j t (a,image j r []) = some (b,image j r l) := by
  have e : V.learn P G c j t a =
      ((collect V).learn P G c j t (a,[])).map Prod.fst :=
    (forget V _).learn P G c j t (a,[])
  rw [e] at u
  obtain ⟨⟨d,l⟩,h,rfl⟩ := Option.map_eq_some_iff.mp u
  refine ⟨l,sim_length P G V c j t a _ l h,h,?_⟩
  have w := (records V j r).learn P G c j t (a,[])
  rw [h] at w
  exact w

end SSEID.Circuit.History
end
