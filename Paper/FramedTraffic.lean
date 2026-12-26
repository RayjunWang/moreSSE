import Paper.FramedStep

/-!
# The honest messages and all accepted widths
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Protocol.Wire.Framed
open Binding Codec Game
open scoped Classical
variable (p : Params) (P : Public p) (G : Generator p) (x : Share p)

theorem starts (D : VerifierString p) :
    step p P G x .initial (.start (write (beginCode p) D)) = (.ready D 0,none) := by
  rw [step,round_trip]

theorem sends (D : VerifierString p) (i : Fin p.rounds) (c : Coins p) :
    step p P G x (.ready D i.val) (.emit c) =
      (.pending D i.val (openings p x c),
        some (write (first p) (message p P G D (openings p x c)))) := by
  rw [step,if_pos i.isLt]

theorem replies (D : VerifierString p) (i : ℕ) (a : Trio (Opening p)) (e : Fin 4) :
    step p P G x (.pending D i a) (.ask i (write challenge e)) =
      (after p D i,some (write (reply p) (select (position e) a))) := by
  rw [step,if_pos rfl,round_trip]

theorem bad_start (v : Bits) (w : v.length ≠ p.k+p.viewBits-1) :
    step p P G x .initial (.start v) = stop p := by
  rw [step,(malformed _ _).mpr w]

theorem bad_ask (s : State p) (i : ℕ) (v : Bits) (h : v.length ≠ 2) :
    step p P G x s (.ask i v) = stop p := by
  cases s <;> simp [step,(malformed challenge v).mpr h]

theorem missing (s : State p) : step p P G x s .missing = stop p := by
  cases s <;> rfl

theorem terminal (u : Event p) : step p P G x .closed u = stop p := by
  cases u <;> rfl

end SSEID.Protocol.Wire.Framed
end
