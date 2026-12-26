import Paper.ExchangeCircuit

/-!
# Circuits for simulation and for the test of a single pad
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol
open scoped Classical

variable {p : ℕ → Params} {A : ℕ → Type} {S : Ports A}
variable {P : ∀ n, A n → Public (p n)} {D : ∀ n, A n → VerifierString (p n)}
variable {G : ∀ n, Generator (p n)}

namespace Session
variable (C : Session S p G P D)
variable {c : ∀ n, A n → Coins (p n)} {z : ∀ n, A n → Share (p n)}
variable {u v : ∀ n, A n → Opening (p n)} {a b r : ∀ n, A n → Mask (p n)}
variable {y : ∀ n, A n → Pad (p n)}

include C

theorem buildFrame (i : ℕ → Position) (hu : Gets S (opening p) u)
    (hv : Gets S (opening p) v) (ha : Gets S (mask p) a) (hb : Gets S (mask p) b)
    (hr : Gets S (mask p) r) (hy : Gets S (pad p) y) :
    Gets S (frameCode p) (fun n x => frame (p n) (G n) (D n x) (i n) (u n x) (v n x)
      (a n x) (b n x) (r n x) (y n x)) :=
  ((((C.commitmentOf hu).paired ((C.commitmentOf hv).paired hy)).unturn i).paired
    ((ha.paired (hb.paired hr)).unturn i)).paired (hu.paired hv)

theorem simulatedPair (i : ℕ → Position) (hc : Gets S (coins p) c) (hy : Gets S (pad p) y) :
    Gets S (frameCode p) (fun n x =>
      Protocol.pair (p n) (P n x) (G n) (D n x) (i n) (c n x) (y n x)) := by
  have hu := (hc.fst.fst.fst.paired hc.fst.snd.fst).paired hc.snd.fst
  have hv := (hc.fst.fst.snd.paired hc.fst.snd.snd.fst).paired hc.snd.snd.fst
  have ha := C.answer (C.constY.turnBy i).fst hu.fst hv.fst
  have hb := hc.fst.snd.snd.snd
  have hn := (Gets.fixed (S:=S) (Q:=mask p) (fun _ => 0)).minus C.scale.w C.scale.gate ha
  simp only [zero_sub] at hn
  exact C.buildFrame i hu hv ha hb (hn.minus C.scale.w C.scale.gate hb) hy

theorem sim {l : ∀ n, A n → Fin 4} (hc : Gets S (coins p) c) (hl : Gets S label l) :
    Gets S (frameCode p) (fun n x =>
      simulated (p n) (P n x) (G n) (D n x) (position (l n x)) (c n x)) := by
  have h := Gets.commit C.scale C.gen C.string (Gets.fixed (fun _ => 0)) hc.snd.snd.snd
  exact Gets.routed (f:=fun n x j =>
    simulated (p n) (P n x) (G n) (D n x) (position j) (c n x))
      C.scale.narrow_frame hl (fun j => C.simulatedPair (fun _ => position j) hc h)

theorem localPair (i : ℕ → Position) (hz : Gets S (share p) z)
    (hc : Gets S (coins p) c) (hy : Gets S (pad p) y) :
    Gets S (frameCode p) (fun n x =>
      localFrame (p n) (P n x) (G n) (D n x) (i n) (z n x) (c n x) (y n x)) := by
  have h := C.openThree hz hc
  have t := C.constY.turnBy i
  exact C.buildFrame i h.fst h.snd.fst
    (C.answer t.fst h.fst.fst h.snd.fst.fst)
    (C.answer t.snd.fst h.snd.fst.fst h.snd.snd.fst)
    (C.answer t.snd.snd h.snd.snd.fst h.fst.fst) hy

theorem hybridFrame (i : ℕ → Position) (flag : ℕ → Bool)
    (hz : Gets S (share p) z) (hc : Gets S (coins p) c) (hy : Gets S (pad p) y) :
    Gets S (frameCode p) (fun n x =>
      localFrame (p n) (P n x) (G n) (D n x) (i n) (z n x) (c n x)
        (y n x + toe (D n x) (Codec.view (p n) (missing (p n) (z n x) (c n x) (flag n))))) := by
  have hm : Gets S (Circuit.view p) (fun n x => missing (p n) (z n x) (c n x) (flag n)) :=
    Gets.ite C.scale.narrow_view (Test.const fun n => flag n = true)
      (C.openThree hz hc).snd.snd.fst (Gets.fixed _)
  exact C.localPair i hz hc (hy.rawPlus C.scale.k (Gets.toeView C.scale C.string hm))

end Session
end SSEID.Circuit
end
