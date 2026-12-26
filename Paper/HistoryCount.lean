import Paper.HistoryLog

/-!
# The number of retained records, including early termination
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {p : Params} {A B L K : Type}

def Counts (V : Plan p A) (f : A → ℕ) := ∀ a, match V.step a with
  | .inl b => f b = f a + 1
  | .inr v => ∀ m y, f (v.next m y) = f a + 1

theorem counts (V : Plan p A) : Counts (collect V) (fun w => w.2.length) := by
  rintro ⟨a,l⟩
  simp only [collect,watch]
  cases V.step a <;> simp [note]

variable (P : Public p) (G : Generator p)

theorem retains {f : A → ℕ} {a : A} {v : Node p A}
    (h : ∀ m y, f (v.next m y) = f a + 1) (u : Frame p) :
    f (v.retain u) = f a + 1 := h _ _

theorem sampled {f : A → ℕ} {a b : A} {v : Node p A}
    (h : ∀ m y, f (v.next m y) = f a + 1) (c : ℕ) (t : Batch p c)
    (e : v.sample P G c t = some b) : f b = f a + 1 := by
  induction c with
  | zero => contradiction
  | succ c ih =>
    rw [Node.sample] at e
    split at e
    · obtain rfl := Option.some.inj e
      exact retains h _
    exact ih _ e

variable {f : A → ℕ} {V : Plan p A} (w : Counts V f)
include w

theorem Counts.interact (z : Share p) (j : ℕ) (t : Fin j → Coins p) (a : A) :
    f (V.interact P G z j t a) = f a + j := by
  induction j generalizing a with
  | zero => rfl
  | succ j ih =>
    have q := w a
    rw [Plan.interact]
    cases e : V.step a with
    | inl b =>
      rw [e] at q
      dsimp only at q ⊢
      rw [ih,q]; omega
    | inr v =>
      rw [e] at q
      dsimp only at q ⊢
      rw [ih]
      have z' : f (v.realNext P G z (t 0)) = f a+1 := q _ _
      omega

end SSEID.Circuit.History
end
