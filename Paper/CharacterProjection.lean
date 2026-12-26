import Paper.EdgePrimitive

/-!
# A uniform cyclic matrix rule for every coordinate
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

def coord (j : ℕ) : SG.Vector (j+1) →+ ZMod (j+1) where
  toFun x := x ⟨j, Nat.lt_succ_self _⟩
  map_zero' := rfl
  map_add' _ _ := rfl

def rule (j : ℕ) : MatrixRule (ZMod (j+1)) := push (SG.rule (j+1)) (coord j)

variable {m n j u v : α → ℕ} {s t : α → Digits}

theorem primitive (hj : Primrec j) (hm : Primrec m) (hn : Primrec n)
    (hs : Primrec s) (ht : Primrec t) :
    Primrec fun x => ((rule (j x)).cost (read (m x) (n x) (s x))
      (read (n x) (m x) (t x))).val := by
  have h : Primrec (fun x => ((m x,n x,j x,s x,t x) : EdgeCoordinate.Input)) :=
    hm.pair (hn.pair (hj.pair (hs.pair ht)))
  exact (EdgeCoordinate.primitive.comp h).of_eq fun _ => rfl

theorem residue (hj : Primrec j) (hm : Primrec m) (hn : Primrec n)
    (hs : Primrec s) (ht : Primrec t) (hu : Primrec u) (hv : Primrec v) :
    PrimrecPred (fun x => (u x : ZMod (j x + 1)) =
      (rule (j x)).cost (read (m x) (n x) (s x)) (read (n x) (m x) (t x)) + v x) := by
  have b := succ.comp hj
  have c := primitive hj hm hn hs ht
  refine (Primrec.eq.comp (nat_mod.comp hu b)
    (nat_mod.comp (nat_add.comp c hv) b)).of_eq ?_
  intro x
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_add, ZMod.natCast_zmod_val]

end WilliamsSSE.Paper.CharacterAlgorithm
end
