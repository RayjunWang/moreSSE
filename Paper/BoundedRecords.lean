import Paper.BoundedEntries
import Paper.BoundedFields

/-!
# Canonical row-major lists, including the empty matrix
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.BoundedRun
open Primrec
open ShortLag (digits)

def record (A : WilliamsSSE.Square) : Code := (A.1,List.ofFn (Binary.stream A))

theorem decode_record (A : WilliamsSSE.Square) : decode (record A) = A := by
  refine congrArg (Sigma.mk A.1) ?_
  ext i j
  change (List.ofFn (Binary.stream A)).getD (i.val*A.1+j.val) 0 = A.2 i j
  rw [Nat.mul_comm i.val A.1,Nat.add_comm (A.1*i.val) j.val]
  let u := Address.pair A.1 (i,j)
  change (List.ofFn (Binary.stream A)).getD u.val 0 = _
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simp)]
  simp [u,Binary.stream]

theorem parsed_record (y : ℕ) :
    record (Binary.Format.parsed y) =
    (Binary.head y,(List.range (Binary.head y * Binary.head y)).map (fun i =>
      Binary.head (Binary.drop (Binary.tail y) i))) := by
  rw [record,Binary.Format.stream_parsed]
  refine Prod.ext rfl ?_
  change List.ofFn (Binary.Format.fields (Binary.head y * Binary.head y) (Binary.tail y)) =
    (List.range (Binary.head y * Binary.head y)).map _
  apply List.ext_getElem
  · rw [List.length_ofFn,List.length_map,List.length_range]
  intro i h k
  rw [List.getElem_ofFn,List.getElem_map,List.getElem_range]
  rfl

theorem parsed_primitive : Primrec fun y => record (Binary.Format.parsed y) := by
  have h := list_map
    (g := fun (y i : ℕ) => Binary.head (Binary.drop (Binary.tail y) i))
    (list_range.comp (nat_mul.comp head_primitive head_primitive))
    (head_primitive.comp (drop_primitive.comp (tail_primitive.comp fst) snd)).to₂
  exact (head_primitive.pair h).of_eq fun y => (parsed_record y).symm

theorem rest_primitive : Primrec Binary.Format.rest :=
  drop_primitive.comp tail_primitive (nat_mul.comp head_primitive head_primitive)

def records (u : Binary.Instances) := (record u.1,record u.2)

theorem records_primitive : Primrec fun y => records (Binary.Format.pair y) :=
  (parsed_primitive.comp tail_primitive).pair
    (parsed_primitive.comp (rest_primitive.comp tail_primitive))

end WilliamsSSE.Paper.Machine.Bit.BoundedRun
end
