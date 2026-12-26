import Paper.SftPrimitive

/-!
# The zero-one overlap matrix as an explicit row-major code
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical

open Primrec

def size (s : Presentation) := (catalogue s).length

theorem size_prim : Primrec size := list_length.comp catalogue_prim

def incidence (s : Presentation) : Matrix (Fin (size s)) (Fin (size s)) ℕ := (graph s).M

theorem incidence_effective : Effective (m := size) (n := size) incidence := by
  let S (z : (Presentation × ℕ) × ℕ) := z.1.1
  let u (z : (Presentation × ℕ) × ℕ) := (catalogue (S z)).getD z.1.2 []
  let v (z : (Presentation × ℕ) × ℕ) := (catalogue (S z)).getD z.2 []
  have hp : Primrec S := fst.comp fst
  have hu : Primrec u := (list_getD []).comp (catalogue_prim.comp hp) (snd.comp fst)
  have hv : Primrec v := (list_getD []).comp (catalogue_prim.comp hp) snd
  refine ⟨_,Primrec.ite (overlap_prim hp hu hv) (Primrec.const 1) (Primrec.const 0),?_⟩
  intro s i j
  change (if overlap s ((catalogue s).getD i.val []) ((catalogue s).getD j.val [])
    then 1 else 0) = mark (overlap s (atIndex s i) (atIndex s j))
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt,
    List.getElem?_eq_getElem j.isLt,Option.getD_some]
  rfl

def presentationCode (s : Presentation) : WilliamsSSE.Code :=
  (size s,Checks.flatten (incidence s))

theorem code_prim : Primrec presentationCode :=
  Primrec.pair size_prim (incidence_effective.flat size_prim size_prim)

theorem decoded (s : Presentation) :
    WilliamsSSE.decode (presentationCode s) = ⟨size s,incidence s⟩ :=
  congrArg (fun M => (⟨size s,M⟩ : Square)) (Checks.rectangle_flatten (incidence s))

end WilliamsSSE.Paper.Conjugacy.SFT
end
