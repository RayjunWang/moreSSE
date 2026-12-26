import Paper.HistoryRead
import Paper.HistorySimulator

/-!
# Every public view contains the original tape and a replayable record
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
open Game Privacy
variable {A B : ℕ → Type} {Q : Ports A} {R : Ports B}
variable {u s : ℕ → ℕ} {G : ∀ n, Generator (level n)}

variable (V : Verifier u A B) (g : ∀ n, Generator (level n)) (k : ℕ → ℕ)
variable (n : ℕ)

theorem real_replays (x : TrueCase (level n) (u n)) (t : B n × RealTape (level n) (k n)) :
    let y := realView (withHistory V k) g k n x t
    y.1 = realView V g k n x t ∧
      Replays (V.plan n x.val.1) (V.start n x.val.1 t.1) t.1 y := by
  obtain ⟨l,h,e,a⟩ := rich_real V g k n x t
  dsimp only
  rw [a]
  refine ⟨rfl,replay_image t.1 h ?_⟩
  rw [← e]
  exact (empty _ _).real _ _ _ _ _

theorem sim_replays (x : Given (level n) (u n))
    (t : B n × TrainingTape (level n) (k n)) (y : Full A B k n)
    (e : simulate (withHistory V k) g k n x t = some y) :
    simulate V g k n x t = some y.1 ∧
      Replays (V.plan n x) (V.start n x t.1) t.1 y := by
  have r := (sim_forget V g k n x t).symm
  rw [e] at r
  change simulate V g k n x t = some y.1 at r
  obtain ⟨l,h,f,q⟩ := sim_success V g k n x t _ r
  refine ⟨r,?_⟩
  rw [Option.some.inj (e.symm.trans q)]
  exact replay_image t.1 h ((empty _ _).sim _ _ _ _ _ f)

end SSEID.Circuit.History
end
