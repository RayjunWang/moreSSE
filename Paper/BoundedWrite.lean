import Paper.BoundedSize

/-!
# A primitive recursive translation of the full input
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

theorem write_primitive : Primrec₂ (fun x : Code => Binary.write (decode x)) := by
  have e : Primrec fun x : Code × ℕ => (entries x.1).foldr Binary.push x.2 :=
    list_foldr (h := fun _ p => Binary.push p.1 p.2) (entries_primitive.comp fst) snd
      (push_primitive.comp (fst.comp snd) (snd.comp snd)).to₂
  refine (push_primitive.comp (fst.comp fst) e).of_eq ?_
  intro p
  simp only [Binary.write,encode_eq,entries_eq]
  rfl

def input (p : Code × Code) := Binary.code (decode p.1,decode p.2)

theorem input_primitive : Primrec input :=
  push_primitive.comp (nat_add.comp (size_primitive.comp fst) (size_primitive.comp snd))
    (write_primitive.comp fst (write_primitive.comp snd (Primrec.const 1)))

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
