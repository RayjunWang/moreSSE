import Paper.ClippedTables

/-!
# Primitive recursion for every fixed clipped program
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]

theorem Term.primitive (p : Term) : p.Primitive := by
  induction p with
  | input =>
    intro X _ b a F hb ha hf
    exact nat_min.comp ha (raise_prim.comp (Primrec.const 2) hb)
  | lit c =>
    intro X _ b a F hb ha hf
    exact nat_min.comp (Primrec.const c) (raise_prim.comp (Primrec.const 2) hb)
  | binary o _ _ h j =>
    intro X _ b a F hb ha hf
    exact nat_min.comp (o.primitive.comp (h hb ha hf) (j hb ha hf))
      (raise_prim.comp (Primrec.const 2) hb)
  | zero _ _ _ h j k =>
    intro X _ b a F hb ha hf
    exact Primrec.ite (Primrec.eq.comp (h hb ha hf) (Primrec.const 0))
      (j hb ha hf) (k hb ha hf)
  | bind _ _ h j =>
    intro X _ b a F hb ha hf
    exact j hb (h hb ha hf) hf
  | loop _ _ _ h j k =>
    intro X _ b a F hb ha hf
    exact k.walk hb ha hf (h hb ha hf) (j hb ha hf)
  | ask _ h =>
    intro X _ b a F hb ha hf
    exact nat_min.comp (hf.read Primrec.id (Primrec.const 0) (h hb ha hf))
      (raise_prim.comp (Primrec.const 2) hb)
  | outer _ h =>
    intro X _ b a F hb ha hf
    exact h hb ha hf.drop
  | table _ v _ h j k =>
    intro X _ b a F hb ha hf
    exact k.lookup hb ha hf (nat_add.comp (nat_min.comp (h hb ha hf) hb)
      (Primrec.const 1)) (j hb ha hf) (fun x => v.clipped_le _ _ _)

end WilliamsSSE.Paper.Machine
end
