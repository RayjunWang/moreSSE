import Paper.CharacterCandidate

/-!
# Subtracting the shift contribution in a computable cyclic group
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

def shift (x : Request) : ℕ :=
  ((rule x.2).cost (ints (src x.1)) (ints (1 : Mat (rows x.1) (rows x.1)))).val

theorem shift_prim : Primrec shift := by
  have m := rows_prim.comp (fst (β := ℕ))
  have h := primitive (snd (α := Presentation) (β := ℕ)) m m
    (record_prim m m (src_eff.comp fst)) (record_prim m m (Effective.unit _))
  exact h.of_eq fun x => by simp only [shift, read_record]

def adjust (j c k t : ℕ) : ℕ := (c + (j+1) - (k*t) % (j+1)) % (j+1)

theorem adjust_eq (j c k : ℕ) (t : ZMod (j+1)) :
    adjust j c k t.val = ((c : ZMod (j+1)) - k • t).val := by
  have h : (k * t.val) % (j+1) ≤ c + (j+1) :=
    (Nat.mod_lt _ (Nat.succ_pos j)).le.trans (Nat.le_add_left ..)
  unfold adjust
  rw [← ZMod.val_natCast, Nat.cast_sub h, ZMod.natCast_mod,
      Nat.cast_add, ZMod.natCast_self, add_zero, Nat.cast_mul, ZMod.natCast_zmod_val,
      nsmul_eq_mul]

def answer (z : Request × Guess) : ℕ :=
  adjust z.1.2 z.2.2.1 (level z.1.1 + z.2.1) (shift z.1)

theorem answer_prim : Primrec answer := by
  have m := succ.comp (snd.comp (fst (α := Request) (β := Guess)))
  have t := nat_add.comp (level_prim.comp (fst.comp (fst (α := Request) (β := Guess)))) (fst.comp snd)
  exact nat_mod.comp (nat_sub.comp (nat_add.comp (fst.comp (snd.comp snd)) m)
    (nat_mod.comp (nat_mul.comp t (shift_prim.comp fst)) m)) m

end WilliamsSSE.Paper.CharacterAlgorithm
end
