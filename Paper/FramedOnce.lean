import Paper.FramedPast

/-!
# The previous round's openings cannot be queried again
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p) (x : Share p)

theorem once {s : State p} {i : ℕ} {v y : Bits}
    (h : (step p P G x s (.ask i v)).2 = some y) (l : List (Event p))
    (j : ℕ) (w : Bits) (old : j ≤ i) :
    step p P G x (follow p P G x (step p P G x s (.ask i v)).1 l)
      (.ask j w) = stop p := by
  obtain ⟨D,_,_,_,_,_,e⟩ := replied p P G x h
  rw [e]
  apply order
  have z := later p P G x l (past_after p D i i le_rfl)
  generalize follow p P G x (after p D i) l = q at z ⊢
  cases q <;> simp only [Past,expected] at * <;> simp_all
  omega

theorem discard (D : VerifierString p) (i : ℕ) (a b : Trio (Opening p))
    (e f : Fin 4) (l : List (Event p)) :
    follow p P G x (step p P G x (.pending D i a) (.ask i (write challenge e))).1 l =
    follow p P G x (step p P G x (.pending D i b) (.ask i (write challenge f))).1 l := by
  rw [replies,replies]

theorem closed_forever (l : List (Event p)) : follow p P G x .closed l = .closed := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    unfold follow
    rw [List.foldl_cons,terminal]
    exact ih

end SSEID.Protocol.Wire.Framed
end
