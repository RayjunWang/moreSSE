import Paper.HistoryReconstruction

/-!
# Fixed-tape consistency of real and simulated records
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

variable {V : Plan p A} {a b : A} {l : List (Row p A)}
variable (P : Public p) (G : Generator p)

theorem Good.sample {v : Node p A}
    (h : Good V a (b,l)) (e : V.step b = .inr v) (c : ℕ) (t : Batch p c)
    {out : A × List (Row p A)}
    (k : (note v (fun h r => r :: h) b l).sample P G c t = some out) :
    Good V a out := by
  induction c with
  | zero => contradiction
  | succ c ih =>
    rw [Node.sample] at k
    split at k
    · obtain rfl := Option.some.inj k
      exact h.keep e _
    exact ih _ k

theorem Good.real {w : A × List (Row p A)} (h : Good V a w) (x : Share p)
    (j : ℕ) (t : Fin j → Coins p) :
    Good V a ((collect V).interact P G x j t w) := by
  induction j generalizing w with
  | zero => exact h
  | succ j ih =>
    obtain ⟨b,l⟩ := w
    rw [Plan.interact]
    simp only [collect,watch]
    cases e : V.step b with
    | inl d => exact ih (h.silent e) _
    | inr v => exact ih (h.keep e _) _

theorem Good.sim {w out : A × List (Row p A)} (h : Good V a w) (c j : ℕ)
    (t : Fin j → Batch p c) (u : (collect V).learn P G c j t w = some out) :
    Good V a out := by
  induction j generalizing w with
  | zero =>
    obtain rfl := Option.some.inj u
    exact h
  | succ j ih =>
    obtain ⟨b,l⟩ := w
    rw [Plan.learn] at u
    simp only [collect,watch] at u
    cases e : V.step b with
    | inl d =>
      rw [e] at u
      exact ih (h.silent e) _ u
    | inr v =>
      rw [e] at u
      dsimp only at u
      obtain ⟨w,y,z⟩ := Option.bind_eq_some_iff.mp u
      exact ih (h.sample P G e _ _ y) _ z

end SSEID.Circuit.History
end
