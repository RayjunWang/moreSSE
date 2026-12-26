import Paper.BoundedLog

/-!
# Converting the ordinary list-of-entries code to the binary matrix stream
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

def entries (x : Code) := (List.range (x.1*x.1)).map fun i => x.2.getD i 0

theorem entries_primitive : Primrec entries :=
  list_map (g := fun (x : Code) i => x.2.getD i 0) (list_range.comp (nat_mul.comp fst fst))
    ((list_getD 0).comp (snd.comp fst) snd).to₂

theorem stream_at (x : Code) (i : Fin (x.1*x.1)) :
    Binary.stream (decode x) i = x.2.getD i.val 0 := by
  let z := (Address.pair x.1).symm i
  have p : z.2.val + x.1 * z.1.val = i.val :=
    congrArg Fin.val ((Address.pair x.1).apply_symm_apply i)
  change x.2.getD (z.1.val*x.1 + z.2.val) 0 = _
  rw [Nat.mul_comm,Nat.add_comm,p]

theorem entries_eq (x : Code) : entries x = List.ofFn (Binary.stream (decode x)) := by
  apply List.ext_getElem
  · simp [entries,decode]
  intro i a b
  simp only [entries,List.getElem_map,List.getElem_range,List.getElem_ofFn]
  exact (stream_at x ⟨i,by simpa [entries] using a⟩).symm

theorem encode_eq (g : Fin m → ℕ) (z : ℕ) :
    Binary.encode g z = (List.ofFn g).foldr Binary.push z := by
  induction m with
  | zero => simp [Binary.encode]
  | succ m ih =>
    rw [Binary.encode,List.ofFn_succ,List.foldr_cons,ih]
    rfl

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
