import Paper.SourceTape

/-! # Replacing the first compressed block -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable (f : Vec n → Vec n)
open Function

abbrev HeadDraw := HeadSeed f × Rows n × Vec (initialWidth f)

def getHead (z : Tape f) : HeadDraw f :=
  (z.2.1.1.2.1,z.1,z.2.1.2.1)
def putHead (z : Tape f) (v : HeadDraw f) : Tape f :=
  let (_,((r,_,d),_,p),b) := z
  (v.2.1,((r,v.1,d),v.2.2,p),b)

theorem refresh_head (t : Tape f → ℚ) :
    avg t = avg (fun z => avg fun v => t (putHead f z v)) :=
  replace_avg (getHead f) (putHead f) (fun _ _ => rfl) (fun _ _ => rfl) _

theorem head_game (t : Public f → Bool) :
    |prob f t (atStage f 0) - prob f t (fun z => z.2.1)| ≤ slackError (n+3) := by
  rw [prob,prob,refresh_head,refresh_head f (fun z => accept (t z.2.1))]
  apply avg_gap
  rintro ⟨x,⟨⟨r,d₀,d⟩,b₀,b⟩,s⟩
  let T := fun (D : HeadSeed f) y => accept (t ((r,D,d),y,b))
  have h := first_gap f T (fun _ _ => hit_bounds _)
  rw [avg_pair,avg_pair (fun v : HeadDraw f =>
    accept (t (putHead f (x,((r,d₀,d),b₀,b),s) v).2.1))]
  simp only [atStage,putHead,Nat.not_lt_zero,if_false]
  simp only [avg_pair (A:=Rows n) (B:=Vec (initialWidth f)),avg_const]
  exact h

end SSEID.Hill
end
