import Paper.CollectWords

/-! # Primitive recursive operations on root words -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Primrec

theorem star_prim : Primrec star := by
  exact list_map (g := fun (_ : Script) (t : Token) => (t.1,t.2.1,minus t.2.2)) list_reverse
    (Primrec.pair (fst.comp snd) (Primrec.pair (fst.comp (snd.comp snd))
      (minus_prim.comp (snd.comp (snd.comp snd))))).to₂

theorem letter_prim {α : Type} [Primcodable α] {i j : α → ℕ} {a : α → Terms}
    (hi : Primrec i) (hj : Primrec j) (ha : Primrec a) :
    Primrec fun x => letter (i x) (j x) (a x) :=
  list_cons.comp (hi.pair (hj.pair ha)) (Primrec.const [])

theorem constant_prim : Primrec constant := by
  have t : Primrec (fun l : List ℕ => l.filter (fun i => decide (i = 0))) :=
    listFilter (Primrec.eq.comp Primrec.id (Primrec.const 0))
  exact Primrec.pair (t.comp fst) (t.comp snd)

theorem atZero_prim : Primrec atZero :=
  list_map (g := fun (_ : Script) (t : Token) => (t.1,t.2.1,constant t.2.2)) Primrec.id
    (Primrec.pair (fst.comp snd) (Primrec.pair (fst.comp (snd.comp snd))
      (constant_prim.comp (snd.comp (snd.comp snd))))).to₂

theorem relative_prim : Primrec relative :=
  list_append.comp Primrec.id (star_prim.comp atZero_prim)

end WilliamsSSE.Paper.CentralWord
end
