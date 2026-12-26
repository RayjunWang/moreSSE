import Paper.CharacterNext

/-!
# Enumerating arbitrary integral products with a specified cyclic charge
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

variable {m n j v : α → ℕ} {u : α → Digits} {A : Family m m} {B : Family n n}

theorem path (hj : Primrec j) (hm : Primrec m) (hn : Primrec n)
    (ha : Effective A) (hb : Effective B) (hu : Primrec u) (hv : Primrec v) :
    Semi (fun x => Chain (rule (j x)) (ints (A x)) (ints (B x))
      (read (m x) (n x) (u x)) (v x)) := by
  let init (x : α) : Node := (m x,record (A x),u x,v x)
  let stop (x : α) := Node.terminal (n x) (record (B x))
  let r (x : α) := Node.Next (rule (j x)) (n x)
  have hi : Primrec init := pair hm (pair (record_prim hm hm ha) (pair hu hv))
  have hs : Primrec stop :=
    pair hn (pair (record_prim hn hn hb)
      (pair (record_prim hn hn (Effective.unit n)) (Primrec.const 0)))
  have hr : Semi (fun z : (α × Node) × Node => r z.1.1 z.1.2 z.2) :=
    next (hj.comp (fst.comp fst)) (hn.comp (fst.comp fst)) (snd.comp fst) snd
  refine (Semi.path r hi hs hr).of_eq ?_
  intro x
  simp only [init,stop,r,Node.path_iff,read_record]

end WilliamsSSE.Paper.CharacterAlgorithm
end
