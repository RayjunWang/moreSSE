import Paper.CharacterClass
import Paper.CharacterTest
import Paper.ForwardMixing

/-!
# Total tests for a vanishing class or an exact list of residues
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

def accepts (p : Presentation) (N : ℕ) (l : List ℕ) : Prop :=
  Valid p ∧ Membership.InGroup (p.1,N,l)

def acceptsBit (z : Request × List ℕ) := Machine.bit (accepts z.1.1 z.1.2 z.2)

theorem accepts_prim : Primrec acceptsBit := by
  have h : PrimrecPred (fun z : Request × List ℕ => accepts z.1.1 z.1.2 z.2) :=
    (valid_prim.comp (fst.comp fst)).and
      (Membership.primitive.comp ((fst.comp (fst.comp fst)).pair ((snd.comp fst).pair snd)))
  classical
  exact Primrec.ite h (Primrec.const 1) (Primrec.const 0)

def zeroTest (f : Request → List ℕ) (x : Request) : ℕ := acceptsBit (x,f x)

theorem zero_computable {f : Request → List ℕ} (h : Computable f) :
    Computable (zeroTest f) := accepts_prim.to_comp.comp (Computable.id.pair h)

def matchesBit (p : Presentation) (l t : List ℕ) := Machine.bit (Valid p ∧ l = t)

theorem primitive_bit {P : α → Prop} (h : PrimrecPred P) :
    Primrec (fun x => Machine.bit (P x)) := by
  classical
  exact Primrec.ite h (Primrec.const 1) (Primrec.const 0)

theorem matches_prim : Primrec (fun z : Presentation × List ℕ × List ℕ =>
    matchesBit z.1 z.2.1 z.2.2) := by
  exact primitive_bit ((valid_prim.comp fst).and (Primrec.eq.comp (fst.comp snd) (snd.comp snd)))

def matchTest (f : Request → List ℕ) (x : Request × List ℕ) :=
  matchesBit x.1.1 (f x.1) x.2

theorem match_computable {f : Request → List ℕ} (h : Computable f) :
    Computable (matchTest f) := by
  have r : Computable (fun x : Request × List ℕ => (x.1.1, f x.1, x.2)) :=
    (fst.comp fst).to_comp.pair ((h.comp fst.to_comp).pair snd.to_comp)
  exact (matches_prim.to_comp.comp r).of_eq fun _ => rfl

end WilliamsSSE.Paper.CharacterAlgorithm
end
