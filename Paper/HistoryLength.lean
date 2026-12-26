import Paper.HistoryCount

/-!
# Every successful simulation records one row per slot
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

variable (P : Public p) (G : Generator p)

theorem Counts.learn {f : A → ℕ} {V : Plan p A} (w : Counts V f)
    (c j : ℕ) (t : Fin j → Batch p c) (a b : A)
    (e : V.learn P G c j t a = some b) :
    f b = f a + j := by
  induction j generalizing a with
  | zero =>
    obtain rfl := Option.some.inj e
    rfl
  | succ j ih =>
    have d := w a
    rw [Plan.learn] at e
    cases r : V.step a with
    | inl u =>
      rw [r] at d e
      have k := ih _ u e
      dsimp only at d
      omega
    | inr v =>
      rw [r] at d e
      dsimp only at d e
      cases g : v.sample P G c (t 0) with
      | none => rw [g] at e; contradiction
      | some u =>
        rw [g] at e
        have k := ih _ u e
        have l := sampled (f:=f) (a:=a) (v:=v) P G d c (t 0) g
        omega

theorem real_length (V : Plan p A) (z : Share p) (j : ℕ)
    (t : Fin j → Coins p) (a : A) :
    ((collect V).interact P G z j t (a,[])).2.length = j :=
  ((counts V).interact P G z j t (a,[])).trans (zero_add _)

theorem sim_length (V : Plan p A) (c j : ℕ)
    (t : Fin j → Batch p c) (a b : A) (l : List (Row p A))
    (e : (collect V).learn P G c j t (a,[]) = some (b,l)) :
    l.length = j :=
  ((counts V).learn P G c j t _ _ e).trans (zero_add _)

end SSEID.Circuit.History
end
