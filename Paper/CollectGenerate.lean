import Paper.CollectBucket

/-! # Generating the elementary relation instances is primitive recursive -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Primrec

open scoped Classical
variable {α : Type} [Primcodable α]

theorem guard_prim {p : α → Prop} [DecidablePred p] {x y : α → Script}
    (hp : PrimrecPred p) (hx : Primrec x) (hy : Primrec y) :
    Primrec fun z => guard (p z) (x z) (y z) :=
  Primrec.ite hp (hx.pair hy) (Primrec.const ([],[]))

theorem inputs_prim {n i j k l : α → ℕ} {a b : α → Terms} {w : α → Script}
    (hn : Primrec n) (hw : Primrec w) (hi : Primrec i) (hj : Primrec j)
    (hk : Primrec k) (hl : Primrec l) (ha : Primrec a) (hb : Primrec b) :
    Primrec fun z => inputs (n z) (w z) (i z) (j z) (k z) (l z) (a z) (b z) := by
  have ij := (Primrec.eq.comp hi hj).not
  have jk := (Primrec.eq.comp hj hk).not
  have ii := letter_prim hi hi ha
  have lhs := letter_prim hi hj ha
  have rhs := letter_prim hi hj hb
  have far := letter_prim hk hl hb
  have near := letter_prim hj hk hb
  have off := guard_prim
    (ij.and (((Primrec.eq.comp hk hl).not).and (((Primrec.eq.comp hi hl).not).and jk)))
    (list_append.comp lhs far) (list_append.comp far lhs)
  have conn := guard_prim (ij.and (jk.and (Primrec.eq.comp hi hk).not))
    (list_append.comp lhs near)
    (list_append.comp (letter_prim hi hk (times_prim.comp ha hb)) (list_append.comp near lhs))
  have linear := guard_prim ij (letter_prim hi hj (plus_prim.comp ha hb))
    (list_append.comp lhs rhs)
  have lift := guard_prim (same_prim hn ha hb) lhs rhs
  have t := letter_prim hi hj (Primrec.const nilTerms)
  exact list_cons.comp (hw.pair hw) (list_cons.comp (ii.pair (Primrec.const []))
    (list_cons.comp (t.pair (Primrec.const [])) (list_cons.comp lift
    (list_cons.comp linear (list_cons.comp off (list_cons.comp conn (Primrec.const [])))))))

theorem initial_prim : Primrec₂ initial := by
  have x : Primrec fun z : ℕ × Request => z.2.2.1 := fst.comp (snd.comp snd)
  have y : Primrec fun z : ℕ × Request => z.2.2.2 := snd.comp (snd.comp snd)
  exact (inputs_prim fst (fst.comp snd) (fst.comp x) (fst.comp (snd.comp x))
    (fst.comp y) (fst.comp (snd.comp y)) (snd.comp (snd.comp x))
    (snd.comp (snd.comp y))).to₂

theorem request_prim : Primrec request :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const ([],(0,0,nilTerms),(0,0,nilTerms)))

end WilliamsSSE.Paper.CentralWord
end
