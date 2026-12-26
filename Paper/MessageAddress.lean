import Paper.MessageSizes
import Paper.FramedQueries

/-!
# Routing a possibly invalid numbered request
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Messages
open Rates Binding Codec Protocol
open scoped Classical
open SSEID.Protocol.Wire.Framed
variable {X : ℕ → Type} {p : ℕ → Params} {S : Ports X}

/-- The only comparisons the receiver makes against the address of a query. -/
def address (p : ℕ → Params) : Ports (fun _ => ℕ) :=
  codeOf (fun n (j : Fin (p n).rounds) x => decide (x = j.val))

def requestPorts (p : ℕ → Params) :=
  Circuit.pair (address p) (payload fun _ => 2)

theorem request_narrow (hp : Scale p) : Narrow (requestPorts p) :=
  (narrow_codeOf _ (poly_fin hp.rounds)).duo (payload_narrow (poly_const 2))

variable {i : ∀ n, X n → Fin (p n).rounds}

theorem test_address (hp : Scale p)
    (hi : Gets S (indicator (fun n => Fin (p n).rounds)) i)
    {f : ∀ n, X n → ℕ} (hf : Gets S (address p) f) :
    Test S (fun n x => f n x = (i n x).val) := by
  apply (Test.some (P:=fun n x (j : Fin (p n).rounds) =>
    i n x = j ∧ f n x = j.val) (poly_fin hp.rounds) ?_).congr
  · intro n x
    simp
  intro j
  apply (hi.matchesAt j).and
  exact Cheap.congr (hf.probe (b:=fun n x => decide (x = (j n).val))
    (fun _ => ⟨_,rfl⟩)) (by intros; simp)

theorem query_gates (hp : Scale p)
    (hi : Gets S (indicator (fun n => Fin (p n).rounds)) i)
    {f : ∀ n, X n → Option (ℕ × Bits)} (hf : Gets S (opt (requestPorts p)) f) :
    Gets S (opt label) (fun n x => readQuery (i n x).val (f n x)) := by
  have eq (j : ℕ) (a : Option (ℕ × Bits)) :
      readQuery j a = a.bind (fun u =>
        if u.1 = j then parse Protocol.Wire.challenge u.2 else none) := by
    cases a <;> rfl
  simp only [eq]
  apply hf.bind (request_narrow hp) narrow_label
  intro t ht
  exact Gets.ite narrow_label.opt (test_address hp hi ht.fst)
    (parse_gates query_layout narrow_label ht.snd) (Gets.fixed fun _ => none)

end SSEID.Circuit.Messages
end
