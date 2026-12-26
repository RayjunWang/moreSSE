import Paper.HistoryExact
import Paper.MessageSizes

/-!
# Circuit encodings of the state, original coins, and slot records
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {X A B : ℕ → Type} {p : ℕ → Params} {S : Ports X}
variable {Q : Ports A} {R : Ports B} {j : ℕ → ℕ}

def row (p : ℕ → Params) (Q : Ports A) : Ports (fun n => Row (p n) (A n)) :=
  Circuit.pair Q (opt (Circuit.pair (vs p) (Circuit.pair (msg p)
    (opt (Circuit.pair label (reply p))))))

def entries (p : ℕ → Params) (Q : Ports A) (j : ℕ → ℕ) :=
  tape (fun n => j n + 1) (opt (row p Q))

def buffer (p : ℕ → Params) (Q : Ports A) (R : Ports B) (j : ℕ → ℕ) :
    Ports (fun n => Buffer (p n) (A n) (B n) (j n)) :=
  Circuit.pair R (entries p Q j)

def state (p : ℕ → Params) (Q : Ports A) (R : Ports B) (j : ℕ → ℕ) :=
  Circuit.pair Q (buffer p Q R j)

theorem fair_narrow (hr : Fair R) : Narrow R := by
  obtain ⟨w,hw,g⟩ := hr
  refine ⟨_,(poly_const (Fintype.card Bool)).add (poly_fin hw),fun n => ?_⟩
  obtain ⟨e,h⟩ := g n
  have a := range_width (fun b : Bool => fun _ : B n => b)
  have b := range_width (fun i : Fin (w n) => fun x : B n => bit (e x i))
  apply (a.pair b).sub
  intro f hf
  rcases h.2 f hf with c|⟨i,rfl⟩
  · exact .inl c
  exact .inr ⟨i,rfl⟩

theorem row_narrow (hp : Scale p) (hq : Narrow Q) : Narrow (row p Q) :=
  hq.duo ((Messages.vs_narrow hp).duo
    (hp.narrow_msg.duo (narrow_label.duo hp.narrow_reply).opt)).opt

theorem state_narrow (hp : Scale p) (hq : Narrow Q) (hr : Fair R) (hj : Poly j) :
    Narrow (state p Q R j) :=
  hq.duo ((fair_narrow hr).duo
    ((row_narrow hp hq).opt.arr (poly_fin (hj.add (poly_const 1)))))

end SSEID.Circuit.History
end
