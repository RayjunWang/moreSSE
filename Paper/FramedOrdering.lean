import Paper.FramedTraffic

/-!
# Malformed, missing and out-of-order events end the session
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p) (x : Share p)

def expected : State p → Event p → Prop
  | .initial,.start v => v.length = p.k+p.viewBits-1
  | .ready _ i,.emit _ => i < p.rounds
  | .pending _ i _,.ask j v => j = i ∧ v.length = 2
  | _,_ => False

theorem order (s : State p) (u : Event p) (h : ¬expected p s u) :
    step p P G x s u = stop p := by
  cases s <;> cases u <;> first | rfl | skip
  · exact bad_start p P G x _ h
  · rw [expected] at h
    rw [step,if_neg h]
  · rename_i D i a j v
    by_cases e : j = i
    · exact bad_ask p P G x _ _ _ (fun y => h ⟨e,y⟩)
    rw [step,if_neg e]

theorem replied {s : State p} {i : ℕ} {v y : Bits}
    (h : (step p P G x s (.ask i v)).2 = some y) :
    ∃ (D : VerifierString p) (a : Trio (Opening p)) (e : Fin 4),
      s = .pending D i a ∧ v = write challenge e ∧
      y = write (reply p) (select (position e) a) ∧
      (step p P G x s (.ask i v)).1 = after p D i := by
  cases s <;> try contradiction
  rename_i D j a
  by_cases k : i = j
  · subst j
    cases r : parse challenge v with
    | none => simp [step,r,stop] at h
    | some e =>
      have z := (parsed challenge v e).mp r
      subst v
      rw [replies] at h
      exact ⟨D,a,e,rfl,rfl,(Option.some.inj h).symm,by rw [replies]⟩
  simp [step,k,stop] at h

end SSEID.Protocol.Wire.Framed
end
