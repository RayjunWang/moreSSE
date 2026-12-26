import Paper.HistoryNode

/-!
# Transport of a fixed interaction and a capped simulation
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

/-- The map keeps every externally visible operation and commutes with
all state updates, including silent ones. -/
def Compatible (V : Plan p A) (W : Plan p B) (f : A → B) : Prop :=
  ∀ a, W.step (f a) = Sum.map f (post f) (V.step a)

variable {V : Plan p A} {W : Plan p B} {f : A → B} (h : Compatible V W f)
variable (P : Public p) (G : Generator p)
include h

theorem Compatible.interact (z : Share p) (j : ℕ) (t : Fin j → Coins p) (a : A) :
    W.interact P G z j t (f a) = f (V.interact P G z j t a) := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    simp only [Plan.interact,h a]
    cases V.step a with
    | inl b => exact ih _ b
    | inr v => exact ih _ (v.realNext P G z (t 0))

theorem Compatible.learn (c j : ℕ) (t : Fin j → Batch p c) (a : A) :
    W.learn P G c j t (f a) = (V.learn P G c j t a).map f := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    simp only [Plan.learn,h a]
    cases V.step a with
    | inl b => exact ih _ b
    | inr v =>
      simp only [Sum.map_inr,post_sample]
      cases v.sample P G c (t 0) with
      | none => rfl
      | some b => exact ih _ b

end SSEID.Circuit.History
end
