import Paper.AffineTable

/-! # Addition and inversion tables transported through a bijection -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.AffineLabels
open Williams Williams.Components Matrix Stationary _root_.WilliamsSSE.Paper.Joint
open WilliamsSSE.Signed (Mat)
variable {I J D : Type} [Fintype I] [Fintype J] [Fintype D]
    [DecidableEq I] [DecidableEq J] [DecidableEq D] {m n p k d q N K i j : ℕ}
    {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix D D ℕ}
    {U : Matrix I J ℕ} {V : Matrix J I ℕ} {R : Matrix J D ℕ} {S : Matrix D J ℕ}
    {g : I → ℕ} {h : J → ℕ}
variable {G : Type} [AddCommGroup G] {F : List (List ℕ)}
open SelfAction (line read_line Report)

def encodeGroup (e : Fin K ≃ G) : Table :=
  ((e.symm 0).val,List.ofFn fun i => (e.symm (-e i)).val,
    List.ofFn fun i => List.ofFn fun j => (e.symm (e i+e j)).val)

theorem read_index {T : Type} (x : T) (f : Fin K → T) (i : Fin K) :
    (List.ofFn f).getD i.val x=f i := by
  have b : i.val < (List.ofFn f).length := by rw [List.length_ofFn];exact i.isLt
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b,Option.getD_some,List.getElem_ofFn]

theorem read_neg (e : Fin K ≃ G) (i : Fin K) :
    neg (encodeGroup e) i=(e.symm (-e i)).val := read_index _ _ _

theorem read_plus (e : Fin K ≃ G) (i j : Fin K) :
    plus (encodeGroup e) i j=(e.symm (e i+e j)).val := by
  simp only [plus,encodeGroup,read_index]

theorem encoded (e : Fin K ≃ G) : GroupLaw K (encodeGroup e) := by
  refine ⟨(e.symm 0).isLt,?_,?_,?_⟩
  · intro i hi
    let a : Fin K := ⟨i,hi⟩
    change neg (encodeGroup e) a<K ∧ plus (encodeGroup e) (e.symm 0) a=a.val ∧
      plus (encodeGroup e) (neg (encodeGroup e) a) a=(e.symm 0).val
    simp only [read_neg,read_plus,Equiv.apply_symm_apply,zero_add,neg_add_cancel,
      Equiv.symm_apply_apply,Fin.isLt,and_self]
  · intro i hi j hj
    rw [read_plus e ⟨i,hi⟩ ⟨j,hj⟩,read_plus e ⟨j,hj⟩ ⟨i,hi⟩,add_comm]
    exact ⟨Fin.isLt _,rfl⟩
  intro i hi j hj k hk
  let a : Fin K := ⟨i,hi⟩
  let b : Fin K := ⟨j,hj⟩
  let c : Fin K := ⟨k,hk⟩
  rw [read_plus e a b,read_plus e b c,read_plus e _ c,read_plus e a _,
    Equiv.apply_symm_apply,Equiv.apply_symm_apply,add_assoc]

end WilliamsSSE.Paper.AffineLabels
end
