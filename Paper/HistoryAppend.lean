import Paper.HistoryPorts

/-!
# Gates for adding a record and preserving the initial coins
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.History
open Rates Binding Codec Protocol
open scoped Classical
variable {X A B : ℕ → Type} {p : ℕ → Params} {S : Ports X}
variable {Q : Ports A} {R : Ports B} {j : ℕ → ℕ}
variable {w : ∀ n, X n → A n × Buffer (p n) (A n) (B n) (j n)}

theorem init_gates (p : ℕ → Params) (j : ℕ → ℕ)
    {a : ∀ n, X n → A n} {r : ∀ n, X n → B n} (ha : Gets S Q a) (hr : Gets S R r) :
    Gets S (state p Q R j) (fun n x => (a n x,image (j n) (r n x) [])) :=
  ha.paired (hr.paired (Gets.fixed fun _ => fun _ => none))

theorem push_gates (hp : Scale p) (hq : Narrow Q) (hj : Poly j)
    {l : ∀ n, X n → Buffer (p n) (A n) (B n) (j n)}
    {e : ∀ n, X n → Row (p n) (A n)}
    (hl : Gets S (buffer p Q R j) l) (he : Gets S (row p Q) e) :
    Gets S (buffer p Q R j) (fun n x => push (l n x) (e n x)) := by
  apply hl.fst.paired
  apply Gets.array (poly_fin (hj.add (poly_const 1)))
  intro i
  let k : ∀ n, Fin (j n + 1) := fun n => ⟨(i n).val-1,by omega⟩
  exact Gets.ite (row_narrow hp hq).opt (Test.const fun n => (i n).val = 0)
    he.some (hl.snd.item k)

theorem skip_gates (hp : Scale p) (hq : Narrow Q) (hj : Poly j)
    (hw : Gets S (state p Q R j) w) :
    Gets S (buffer p Q R j) (fun n x => push (w n x).2 ((w n x).1,none)) :=
  push_gates hp hq hj hw.snd (hw.fst.paired (Gets.fixed fun _ => none))

theorem receive_gates (hp : Scale p) (hq : Narrow Q) (hj : Poly j)
    (hw : Gets S (state p Q R j) w)
    {D : ∀ n, X n → VerifierString (p n)} {m : ∀ n, X n → Message (p n)}
    {y : ∀ n, X n → Option (Fin 4 × Reply (p n))}
    (hd : Gets S (vs p) D) (hm : Gets S (msg p) m)
    (hy : Gets S (opt (Circuit.pair label (reply p))) y) :
    Gets S (buffer p Q R j) (fun n x => push (w n x).2
      ((w n x).1,some (D n x,m n x,y n x))) :=
  push_gates hp hq hj hw.snd (hw.fst.paired (hd.paired (hm.paired hy)).some)

end SSEID.Circuit.History
end
