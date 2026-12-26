import Paper.CharacterValidation

/-!
# A candidate consists of a delay, a residue and a signed product
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

def Candidate (x : Request) (y : Guess) : Prop :=
  let p := x.1
  let Y := read (rows p) (cols p) y.2.2
  Y = ints (src p) ^ y.1 * left p ∧
    Chain (rule x.2) (ints (src p)) (ints (dst p)) Y (y.2.1 : ZMod (x.2+1))

theorem enumerable : Semi fun z : Request × Guess => Candidate z.1 z.2 := by
  have r : Primrec (fun z : Request × Guess => z.1.1) := fst.comp fst
  have m := rows_prim.comp r
  have n := cols_prim.comp r
  have ha := src_eff.comp r
  have hb := dst_eff.comp r
  have p := path (snd.comp fst) m n ha hb (snd.comp (snd.comp snd)) (fst.comp (snd.comp snd))
  have h := (castPower m ha (fst.comp snd)).mul m (left_eff.comp r)
  have y := ZEffective.digits (fun z : Request × Guess => rows z.1.1) n (snd.comp (snd.comp snd))
  exact (Semi.of_prim (ZEffective.eq m n y h)).and p

theorem inhabited (x : Request) (h : Valid x.1) : ∃ y, Candidate x y := by
  obtain ⟨k,u,w⟩ := integral (rule x.2) h.forward h.first h.second
  obtain ⟨y,hy⟩ := read_onto (ints (src x.1) ^ k * left x.1)
  refine ⟨(k,u.val,y),hy,?_⟩
  dsimp only
  rw [hy, ZMod.natCast_zmod_val]
  exact w

theorem chooseCandidate : ∃ f : Request → Guess, Computable f ∧
    ∀ x, Valid x.1 → Candidate x (f x) := by
  have e : Semi (fun z : Request × Guess => ¬ Valid z.1.1 ∨ Candidate z.1 z.2) :=
    (Semi.of_prim (valid_prim.not.comp (fst.comp fst))).or enumerable
  have a (x : Request) : ∃ y, ¬ Valid x.1 ∨ Candidate x y := by
    by_cases h : Valid x.1
    · obtain ⟨y,hy⟩ := inhabited x h
      exact ⟨y,Or.inr hy⟩
    · exact ⟨default,Or.inl h⟩
  obtain ⟨f,hf,v⟩ := select (R := fun x y => ¬ Valid x.1 ∨ Candidate x y) e a
  exact ⟨f,hf,fun x h => (v x).resolve_left (not_not.mpr h)⟩

end WilliamsSSE.Paper.CharacterAlgorithm
end
