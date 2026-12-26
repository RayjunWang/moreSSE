import Paper.MessageSizes
import Paper.FramedPeer

/-!
# Circuits for advancing or resetting the session registers
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed
variable {X A : ℕ → Type} {p : ℕ → Params} {S : Ports X} {Q : Ports A}

variable {a : ∀ n, X n → A n} {i : ∀ n, X n → Fin (p n).rounds}
variable {m : ∀ n, X n → Memory (p n) (A n)}

theorem restart_gates (p : ℕ → Params) (ha : Gets S Q a) :
    Gets S (memory p Q) (fun n x => restart (p n) (a n x)) :=
  ha.paired (Gets.fixed (fun n => (firstSlot (p n),none)))

theorem advance_gates (hp : Scale p) (hq : Narrow Q)
    (hi : Gets S (indicator (fun n => Fin (p n).rounds)) i) (ha : Gets S Q a)
    {D : ∀ n, X n → Option (VerifierString (p n))} (hd : Gets S (opt (vs p)) D) :
    Gets S (memory p Q) (fun n x => advanceSlot (p n) (i n x) (a n x) (D n x)) := by
  let j := fun n (s : Fin (p n).rounds) =>
    if h : s.val+1 < (p n).rounds then (⟨s.val+1,h⟩ : Fin (p n).rounds) else firstSlot (p n)
  apply hi.chooseFrom (poly_fin hp.rounds) (memory_narrow hp hq)
    (f:=fun n x k => advanceSlot (p n) k (a n x) (D n x))
  intro k
  have v : Gets S (indicator (fun n => Fin (p n).rounds)) (fun n _ => j n (k n)) :=
    Gets.fixed _
  let w := fun n => (k n).val + 1 < (p n).rounds
  have e := Gets.ite (vs_narrow hp).opt (Test.const (S:=S) w) hd (Gets.fixed fun _ => none)
  apply (ha.paired (v.paired e)).congr
  intro n x
  unfold advanceSlot
  by_cases h : w n
  · simp [j,w] at h ⊢
    simp [h]
  · simp [j,w] at h ⊢
    simp [Nat.not_lt.mpr h,restart]

theorem at_start (hm : Gets S (memory p Q) m) :
    Test S (fun n x => (m n x).2.1.val = 0) := by
  apply (hm.snd.fst.matchesAt fun n => firstSlot (p n)).congr
  intro n x
  exact Fin.ext_iff

end SSEID.Circuit.Messages
end
