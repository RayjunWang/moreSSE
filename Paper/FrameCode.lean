import Paper.BitArray
import Paper.QuadraticCircuit

/-!
# Exchange formats, challenge selection and cyclic routing
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol
open scoped Classical

def trio {B : ℕ → Type} (Q : Ports B) : Ports (fun n => Trio (B n)) :=
  Circuit.pair Q (Circuit.pair Q Q)

def opening (p : ℕ → Params) : Ports (fun n => Opening (p n)) :=
  Circuit.pair (Circuit.view p) (Circuit.seed p)
def msg (p : ℕ → Params) : Ports (fun n => Message (p n)) :=
  Circuit.pair (trio (pad p)) (trio (mask p))
def reply (p : ℕ → Params) : Ports (fun n => Reply (p n)) :=
  Circuit.pair (opening p) (opening p)
def frameCode (p : ℕ → Params) : Ports (fun n => Frame (p n)) :=
  Circuit.pair (msg p) (reply p)
def coins (p : ℕ → Params) : Ports (fun n => Coins (p n)) :=
  Circuit.pair (Circuit.pair (Circuit.pair (share p) (share p)) (trio (mask p)))
    (trio (Circuit.seed p))
def label : Ports (fun _ => Fin 4) := finBits (fun _ => 2)

variable {p : ℕ → Params} {A B : ℕ → Type} {S : Ports A} {Q : Ports B}

theorem Narrow.triple (h : Narrow Q) : Narrow (trio Q) := h.duo (h.duo h)
theorem narrow_label : Narrow label := narrow_finBits (poly_const 2)

namespace Scale
variable (hp : Scale p)
include hp
theorem narrow_opening : Narrow (opening p) :=
  hp.narrow_view.duo (narrow_raw hp.tau)
theorem narrow_msg : Narrow (msg p) :=
  (narrow_raw hp.k).triple.duo hp.narrow_mask.triple
theorem narrow_reply : Narrow (reply p) := hp.narrow_opening.duo hp.narrow_opening
theorem narrow_frame : Narrow (frameCode p) := hp.narrow_msg.duo hp.narrow_reply
theorem narrow_coins : Narrow (Circuit.coins p) :=
  ((hp.narrow_share.duo hp.narrow_share).duo hp.narrow_mask.triple).duo
    (narrow_raw hp.tau).triple
end Scale

theorem Layout.triple {X : Type} {s : Code X} {w : ℕ} {e : X ≃ Vec w}
    (h : Layout s e) :
    Layout (duo s (duo s s)) (Protocol.Wire.triple e) :=
  (h.prod (h.prod h)).cast (by ring)

theorem coins_layout (p : ℕ → Params) (n : ℕ) :
    Layout (coins p n) (Protocol.Wire.coins (p n)) := by
  have s := (residue_layout (p n).w).vector (Codec.index (p n))
  have m := (residue_layout (p n).w).vector (Codec.gates (p n))
  have t := Layout.refl (p n).tau
  exact (((s.prod s).prod m.triple).prod t.triple).cast
    (by unfold Params.proverCoins; ring)

theorem msg_layout (p : ℕ → Params) (n : ℕ) :
    Layout (msg p n) (Protocol.Wire.first (p n)) := by
  have m := (residue_layout (p n).w).vector (Codec.gates (p n))
  exact ((Layout.refl (p n).k).triple.prod m.triple).cast (by ring)

theorem reply_layout (p : ℕ → Params) (n : ℕ) :
    Layout (reply p n) (Protocol.Wire.reply (p n)) := by
  have o := (view_layout p n).prod (Layout.refl (p n).tau)
  exact (o.prod o).cast (by ring)

variable {l t : ∀ n, A n → Fin 4}

theorem Gets.labelEq (h : Gets S label l) (k : Gets S label t) :
    Test S (fun n x => l n x = t n x) := by
  have hf : Gets S (raw fun _ => 2) (fun n x => Protocol.Wire.challenge (l n x)) :=
    serialize (fun _ => field_layout 2) h
  have hg : Gets S (raw fun _ => 2) (fun n x => Protocol.Wire.challenge (t n x)) :=
    serialize (fun _ => field_layout 2) k
  exact (hf.rawEq (poly_const 2) hg).congr fun _ _ => Protocol.Wire.challenge.injective.eq_iff

theorem Gets.routed {f : ∀ n, A n → Fin 4 → B n}
    (hw : Narrow Q) (h : Gets S label l)
    (k : ∀ i : Fin 4, Gets S Q (fun n x => f n x i)) :
    Gets S Q (fun n x => f n x (l n x)) := by
  have e (i : Fin 4) := h.labelEq (fixed (fun _ => i))
  apply (ite hw (e 0) (k 0) (ite hw (e 1) (k 1) (ite hw (e 2) (k 2) (k 3)))).congr
  intro n x
  generalize l n x = i
  fin_cases i <;> rfl

variable {u : ∀ n, A n → Trio (B n)}

theorem Gets.turnBy (h : Gets S (trio Q) u) (i : ℕ → Position) :
    Gets S (trio Q) (fun n x => rotate (i n) (u n x)) := by
  have a := h.snd.fst.paired (h.snd.snd.paired h.fst)
  have b := h.snd.snd.paired (h.fst.paired h.snd.fst)
  apply four h a b b
  intro n
  cases i n with
  | first => exact .inl rfl
  | second => exact .inr (.inl rfl)
  | third => exact .inr (.inr (.inl rfl))

theorem Gets.unturn (h : Gets S (trio Q) u) (i : ℕ → Position) :
    Gets S (trio Q) (fun n x => (rotate (i n)).symm (u n x)) := by
  apply (h.turnBy (fun n => match i n with
    | .first => .first | .second => .third | .third => .second)).congr
  intro n x
  cases i n <;> rfl

end SSEID.Circuit
end
