import Paper.CharacterOutput
import Paper.CountMembership

/-!
# Encoding subgroup membership as a register program
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm.Membership
open Primrec Machine Williams.PositiveDelay

abbrev Input := Code × ℕ × List ℕ

def attach (x : Input) : EdgeCoordinate.Input :=
  (x.1.1,x.1.2.sum,x.2.1,(x.1.2,[]),(x.2.2,[]))

def view := EdgeCoordinate.view.after attach
def query : Query view EdgeCoordinate.view :=
  ⟨attach, fun _ => rfl, Can.tag, 0, fun _ => rfl⟩

theorem attach_prim : Primrec attach :=
  (fst.comp fst).pair ((Weighted.sum_prim.comp (snd.comp fst)).pair
    ((fst.comp snd).pair (((snd.comp fst).pair (Primrec.const [])).pair
      ((snd.comp snd).pair (Primrec.const [])))))

theorem extract {f : Input → ℕ} (h : Can view f) : Primrec f :=
  h.primitive (EdgeCoordinate.size_prim.comp attach_prim)
    (EdgeCoordinate.tag_prim.comp attach_prim) (EdgeCoordinate.feed_prim.along attach_prim)
    (fun x => EdgeCoordinate.view_extends (attach x))

def order (x : Input) := x.1.1
def matrix (x : Input) : WilliamsSSE.Signed.Mat (order x) (order x) := (WilliamsSSE.decode x.1).2
def cutoff (x : Input) := x.2.1

theorem order_can : Can view order := EdgeCoordinate.rows.pull query
theorem period_can : Can view cutoff := EdgeCoordinate.coord.pull query

theorem period_short : Short view cutoff :=
  (EdgeCoordinate.short.pull query).mono (fun _ => Nat.le_succ _)

end WilliamsSSE.Paper.CharacterAlgorithm.Membership
end
