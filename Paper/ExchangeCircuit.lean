import Paper.FrameCode

/-!
# Local computation, messages and honest verification
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol
open scoped Classical

variable {p : ℕ → Params} {A B : ℕ → Type} {S T : Ports A}
variable {P : ∀ n, A n → Public (p n)} {D : ∀ n, A n → VerifierString (p n)}
variable {G : ∀ n, Generator (p n)}

structure Session (S : Ports A) (p : ℕ → Params) (G : ∀ n, Generator (p n))
    (P : ∀ n, A n → Public (p n)) (D : ∀ n, A n → VerifierString (p n)) : Prop where
  scale : Scale p
  gen : GenSize p G
  key : Gets S (pub p) P
  fmt : ∀ n x, format (p n) (P n x)
  string : Gets S (vs p) D

namespace Session
variable (C : Session S p G P D)
include C

theorem during (h : Easy T S) : Session T p G P D :=
  ⟨C.scale,C.gen,C.key.during h,C.fmt,C.string.during h⟩

theorem on (R : ∀ n, A n → Prop) :
    Session (restrict S R) p G (fun n x => P n x.val) (fun n x => D n x.val) :=
  ⟨C.scale,C.gen,C.key.restrictTo _,fun n x => C.fmt n x.val,C.string.restrictTo _⟩

variable {f g : ∀ n, A n → Codec.View (p n)} {b : ∀ n, A n → Mask (p n)}
variable {c : ∀ n, A n → Coins (p n)} {z : ∀ n, A n → Share (p n)}

theorem constY : Gets S (trio (mask p)) (fun n x => Protocol.constants (p n) (P n x)) :=
  (Gets.quadratic C.scale (Gets.fixed _) C.key C.fmt).paired
    ((Gets.fixed _).paired (Gets.fixed _))

theorem answer (hb : Gets S (mask p) b) (hf : Gets S (Circuit.view p) f)
    (hg : Gets S (Circuit.view p) g) :
    Gets S (mask p) (fun n x => localY (p n) (P n x) (b n x) (f n x) (g n x)) := by
  have hu := (hf.fst.plus C.scale.w C.scale.index hg.fst).quadratic C.scale C.key C.fmt
  have hv := hg.fst.quadratic C.scale C.key C.fmt
  exact (((hu.minus C.scale.w C.scale.gate hv).plus C.scale.w C.scale.gate hb).plus
    C.scale.w C.scale.gate hf.snd).minus C.scale.w C.scale.gate hg.snd

theorem openThree (hz : Gets S (share p) z) (hc : Gets S (coins p) c) :
    Gets S (trio (opening p)) (fun n x => openings (p n) (z n x) (c n x)) := by
  have hu := hc.fst.fst.fst
  have hv := hc.fst.fst.snd
  have hw := (hz.minus C.scale.w C.scale.index hu).minus C.scale.w C.scale.index hv
  exact ((hu.paired hc.fst.snd.fst).paired hc.snd.fst).paired
    (((hv.paired hc.fst.snd.snd.fst).paired hc.snd.snd.fst).paired
      ((hw.paired hc.fst.snd.snd.snd).paired hc.snd.snd.snd))

theorem commitmentOf {a : ∀ n, A n → Opening (p n)} (ha : Gets S (opening p) a) :
    Gets S (pad p) (fun n x => commitOpen (p n) (G n) (D n x) (a n x)) :=
  Gets.commit C.scale C.gen C.string ha.fst ha.snd

theorem send {a : ∀ n, A n → Trio (Opening (p n))} (ha : Gets S (trio (opening p)) a) :
    Gets S (msg p) (fun n x => message (p n) (P n x) (G n) (D n x) (a n x)) := by
  have hu := ha.fst
  have hv := ha.snd.fst
  have hw := ha.snd.snd
  exact ((C.commitmentOf hu).paired ((C.commitmentOf hv).paired (C.commitmentOf hw))).paired
    ((C.answer C.constY.fst hu.fst hv.fst).paired
      ((C.answer (Gets.fixed _) hv.fst hw.fst).paired
       (C.answer (Gets.fixed _) hw.fst hu.fst)))

theorem exchange (hz : Gets S (share p) z) (hc : Gets S (coins p) c)
    {i : ∀ n, A n → Fin 4} (hi : Gets S label i) :
    Gets S (frameCode p) (fun n x =>
      honest (p n) (P n x) (G n) (D n x) (z n x) (position (i n x)) (c n x)) := by
  have h := C.openThree hz hc
  apply Gets.paired (C.send h)
  apply Gets.routed (f:=fun n x j => select (position j) (openings (p n) (z n x) (c n x)))
    C.scale.narrow_reply hi
  intro j
  have hr := h.turnBy (fun _ => position j)
  exact hr.fst.paired hr.snd.fst

theorem verify {m : ∀ n, A n → Message (p n)} {a : ∀ n, A n → Reply (p n)}
    (hm : Gets S (msg p) m) (ha : Gets S (reply p) a) (i : ℕ → Position) :
    Test S (fun n x => checks (p n) (P n x) (G n) (D n x) (m n x) (i n) (a n x)) := by
  have h := hm.snd
  have sum := ((h.fst.plus C.scale.w C.scale.gate h.snd.fst).plus
    C.scale.w C.scale.gate h.snd.snd).same C.scale.w C.scale.gate (Gets.fixed (fun _ => 0))
  have k := hm.fst.turnBy i
  have t := C.answer (C.constY.turnBy i).fst ha.fst.fst ha.snd.fst
  exact sum.and (((C.commitmentOf ha.fst).rawEq C.scale.k k.fst).and
    (((C.commitmentOf ha.snd).rawEq C.scale.k k.snd.fst).and
    ((h.turnBy i).fst.same C.scale.w C.scale.gate t)))

end Session
end SSEID.Circuit
end
