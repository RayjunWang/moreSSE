import Paper.ClippedRows

/-!
# Iteration over finite rows computes every table lookup
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Primrec
variable {α β : Type} [Primcodable α] [Primcodable β]

variable {b a d r : α → ℕ} {F : α → Feed} {w : Term}

theorem Term.Primitive.next (hw : w.Primitive) (hb : Primrec b) (ha : Primrec a)
    (hf : PFeed F) : Primrec₂ (fun x => w.nextRow (b x) (F x) (a x)) := by
  unfold Primrec₂ Term.nextRow
  refine snapshot_prim (hb.comp fst) ?_
  unfold Primrec₂ Term.frame
  exact hw (hb.comp (fst.comp fst))
    (Primrec₂.natPair.comp (ha.comp (fst.comp fst)) (Primrec₂.natPair.comp (fst.comp (snd.comp fst)) snd))
    ((hf.along (fst.comp fst)).row (snd.comp (snd.comp fst)))

theorem Term.Primitive.lookup (hw : w.Primitive) (hb : Primrec b) (ha : Primrec a)
    (hf : PFeed F) (hd : Primrec d) (hr : Primrec r) (e : ∀ x, r x ≤ 2^(b x)) :
    Primrec fun x => pages (w.frame (b x) (F x) (a x)) (d x) (r x) := by
  have h : Primrec fun x => snapshot (b x) (pages (w.frame (b x) (F x) (a x)) (d x)) :=
    byIteration (g := fun x i => snapshot (b x) (pages (w.frame (b x) (F x) (a x)) i))
      hd (snapshot_prim hb (h := fun _ _ => 0) (Primrec.const 0)) (hw.next hb ha hf)
      (fun x => w.nextRow_eq _ _ _)
  exact ((list_getD 0).comp h hr).of_eq fun x => snapshot_read _ _ _ (e x)

theorem Term.Primitive.walk (hw : w.Primitive) (hb : Primrec b) (ha : Primrec a)
    (hf : PFeed F) (hd : Primrec d) (hr : Primrec r) :
    Primrec fun x => Machine.walk (r x)
      (fun i z => w.clipped (b x) (F x) (Nat.pair (a x) (Nat.pair i z))) (d x) := by
  let step := fun x (q : ℕ × ℕ) => w.clipped (b x) (F x) (Nat.pair (a x) (Nat.pair q.1 q.2))
  have p : Primrec₂ step := hw (hb.comp fst)
    (Primrec₂.natPair.comp (ha.comp fst) (Primrec₂.natPair.comp (fst.comp snd) (snd.comp snd))) (hf.along fst)
  exact byIteration (g := fun x => Machine.walk (r x) (fun i z => step x (i,z)))
    hd hr p (fun _ _ => rfl)

end WilliamsSSE.Paper.Machine
end
