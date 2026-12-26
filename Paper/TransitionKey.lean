import Paper.SearchHypothesis

/-!
# Every formatted endpoint pair can be supplied on the key wires
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Transitions
open Rates Binding Codec Protocol
open scoped Classical
variable {X : ℕ → Type} {p : ℕ → Params} {I : Ports X}

def keyOf {p : Params} (P : Public p) (h : format p P) : Key p :=
  (fun i j => ⟨P.1 i j,h.1 i j⟩, fun i j => ⟨P.2 i j,h.2 i j⟩)

theorem unpack_keyOf {p : Params} (P : Public p) (h : format p P) :
    Endpoint.unpack p (keyOf P h) = P := rfl

theorem keyOf_unpack {p : Params} (k : Key p) :
    keyOf (Endpoint.unpack p k) (unpack_fmt p k) = k := rfl

theorem key_gates (hp : Scale p) {P : ∀ n, X n → Public (p n)}
    (h : Gets I (pub p) P) (hf : ∀ n x, format (p n) (P n x)) :
    Gets I (pairBits p) (fun n x => keyOf (P n x) (hf n x)) := by
  apply Gets.paired
  · apply Gets.array (poly_fin hp.d)
    intro i
    apply Gets.array (poly_fin hp.d)
    intro j
    exact Gets.via_iff.mpr ((h.fst.item i).item j)
  · apply Gets.array (poly_fin hp.d)
    intro i
    apply Gets.array (poly_fin hp.d)
    intro j
    exact Gets.via_iff.mpr ((h.snd.item i).item j)

end SSEID.Circuit.Transitions
end
