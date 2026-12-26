import Paper.EdgeInput

/-!
# Effective size, input tag and data feed
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.EdgeCoordinate
open Primrec Machine
open WilliamsSSE.Signed (Digits)

theorem cells_prim : Primrec cells :=
  list_cons.comp (fst.comp (fst.comp (snd.comp (snd.comp snd))))
    (list_cons.comp (snd.comp (fst.comp (snd.comp (snd.comp snd))))
      (list_cons.comp (fst.comp (snd.comp (snd.comp (snd.comp snd))))
        (list_cons.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
          (Primrec.const []))))

theorem tag_prim : Primrec tag :=
  Primrec₂.natPair.comp fst (Primrec₂.natPair.comp (fst.comp snd) (fst.comp (snd.comp snd)))

theorem cell_sums {X : Type} [Primcodable X] {f : X → List (List ℕ)} (hf : Primrec f) :
    Primrec fun x => (f x).map List.sum := by
  have p : Primrec₂ (fun (_ : X) (l : List ℕ) => l.sum) :=
    Weighted.sum_prim.comp snd
  exact list_map hf p

theorem size_prim : Primrec size := by
  have p : Primrec (fun x => m x + n x + width x) :=
    nat_add.comp (nat_add.comp fst (fst.comp snd)) (succ.comp (fst.comp (snd.comp snd)))
  exact nat_add.comp p (Weighted.sum_prim.comp (cell_sums cells_prim))

def feed (x : Input) : Feed := fun _ => tape x

theorem feed_prim : PFeed feed :=
  (list_getD 0).comp ((list_getD []).comp (cells_prim.comp fst)
    (fst.comp (unpair.comp (snd.comp snd)))) (snd.comp (unpair.comp (snd.comp snd)))

theorem view_extends (x : Input) : Extends (view.env x) (feed x) := by
  rintro (_|j) M e
  · have h : (fun i y => tape x i = y) = M := by simpa [view] using e
    subst M
    exact fun _ _ r => r
  · simp [view] at e

theorem extract {f : Input → ℕ} (r : Can view f) : Primrec f :=
  r.primitive size_prim tag_prim feed_prim view_extends

end WilliamsSSE.Paper.EdgeCoordinate
end
