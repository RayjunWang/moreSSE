import Paper.HistoryVerifier

/-!
# An explicit full-view simulator with the same failure event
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
variable (n : ℕ) (x : Given (level n) (u n))
variable (t : B n × TrainingTape (level n) (k n))

theorem sim_failure :
    simulate (withHistory V k) g k n x t = none ↔ simulate V g k n x t = none :=
  failure (V.plan n x) (Endpoint.unpack _ x.1) (g n) t.1
    (V.start n x t.1) (level n).rounds (Sessions level k n) t.2

theorem sim_success (b : A n) (hb : simulate V g k n x t = some b) :
    ∃ l : List (Row (level n) (A n)), l.length = Sessions level k n ∧
      (collect (V.plan n x)).learn (Endpoint.unpack (level n) x.1) (g n)
        (level n).rounds (Sessions level k n) t.2 (V.start n x t.1,[]) = some (b,l) ∧
      simulate (withHistory V k) g k n x t =
        some (b,image (Sessions level k n) t.1 l) :=
  success (V.plan n x) (Endpoint.unpack _ x.1) (g n) t.1
    (V.start n x t.1) (level n).rounds (Sessions level k n) t.2 b hb

theorem sim_forget :
    (simulate (withHistory V k) g k n x t).map Prod.fst = simulate V g k n x t := by
  cases h : simulate V g k n x t with
  | none => rw [(sim_failure V g k n x t).mpr h];rfl
  | some b =>
    obtain ⟨_,_,_,e⟩ := sim_success V g k n x t b h
    rw [e];rfl

end SSEID.Circuit.History
end
