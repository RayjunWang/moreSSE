import Paper.LabelBytes

/-! # A uniform device computing the exact matrix of any label -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}
open Williams.Layer Symbols
open scoped Fin.CommRing
variable {N : ℕ} {v : ∀ x, SG.Vector (n x)}
open Machine.Binary
open ShortLag (digits)

theorem level : Brief view (fun z => z.1) :=
  ⟨(Can.tag (Γ:=view)).head.congr fun _ => head_push ..,Tiny.index⟩

theorem rest : Can view fun z => encode (residues z) 1 :=
  (Can.tag (Γ:=view)).tail.congr fun _ => tail_push ..

theorem decoded : Colors view (fun z => -z.2) := by
  intro V Δ w j h
  apply h.can.zero.branch
  · exact (Can.lit 0).congr fun y => (zero_slot _ _ y.property).symm
  let Q y := ¬ (j y).val = 0
  let g := Query.incl Δ Q
  let r := w.comp g
  let l (y : Subtype Q) : Fin ((r y).1-1) :=
    ⟨(j (g y)).val-1,by
      have u : (j (g y)).val ≠ 0 := y.property
      change (j (g y)).val-1 < (w (g y)).1-1
      omega⟩
  have e : Index (Δ.sub Q) l := (h.can.pull g).sub (.lit 1)
  exact ((rest.pull r).field (k:=l) ((level.pull r).sub (.lit 1)) e).congr fun y =>
    later (w (g y)) (j (g y)) y.property

def output (z : Request) := write (representative z.2) 1

theorem level_time : Polytime (fun z => z.1) input output := by
  have h : Colors view (fun z => z.2) := decoded.neg.congr fun _ => neg_neg _
  exact (construct level h).compute

theorem bit_time : Polytime (fun z => (input z).size) input output :=
  level_time.rebase (Tiny.index.mono fun z => (bit_bounds z).1)

end WilliamsSSE.Paper.Fast.Materialize
end
