import Paper.BoundedEntries

/-!
# Primitive recursion for the bit size on both endpoints
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)
variable {Q : Type} {k t m : ℕ}

theorem size_eq (x : Code) :
    ShortLag.size (decode x) = digits x.1 + ((entries x).map digits).sum := by
  rw [entries_eq,List.map_ofFn,List.sum_ofFn]
  unfold ShortLag.size
  congr 1
  let f := fun i => digits (Binary.stream (decode x) i)
  have p := Equiv.sum_comp (Address.pair (decode x).1) f
  rw [Fintype.sum_prod_type] at p
  refine Eq.trans ?_ p
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp only [f,Binary.stream,Equiv.symm_apply_apply]

theorem sum_primitive : Primrec (List.sum : List ℕ → ℕ) := by
  have t : Primrec (fun L : List ℕ => L.foldr (· + ·) 0) :=
    list_foldr (h := fun _ p => p.1+p.2) Primrec.id (Primrec.const 0)
      (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂
  apply t.of_eq
  intro x
  induction x <;> simp_all

theorem size_primitive : Primrec (fun x : Code => ShortLag.size (decode x)) := by
  have w := list_map (g := fun (_ : Code) i => digits i) entries_primitive
    (digits_primitive.comp snd).to₂
  exact (nat_add.comp (digits_primitive.comp fst) (sum_primitive.comp w)).of_eq
    (fun x => (size_eq x).symm)

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
