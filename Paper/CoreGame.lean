import Paper.SourceTape

/-! # The ideal one-bit contributions give a fresh compressed block -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable (f : Vec n → Vec n)
open Function

abbrev ViewDraw (i : Stage n) := Rows n × CoreSeed f i × Strip n × Vec (laterWidth f i)

def getCore (i : Stage n) (z : Tape f) : ViewDraw f i :=
  (z.1,z.2.1.1.2.2 i,z.2.2,z.2.1.2.2 i)

def putCore (i : Stage n) (z : Tape f) (a : ViewDraw f i) : Tape f :=
  let (_,((r,d₀,d),p,y),_) := z
  (a.1,((r,d₀,update d i a.2.1),p,update y i a.2.2.2),a.2.2.1)

theorem refresh_core (i : Stage n) (t : Tape f → ℚ) :
    avg t = avg (fun z => avg fun a => t (putCore f i z a)) := by
  apply replace_avg (getCore f i)
  · intro z y; simp [getCore,putCore]
  intro z y; simp [getCore,putCore]

def emit (i : Stage n) (z : Tape f) (x : Rows n) (D : CoreSeed f i)
    (w : Vec (laterWidth f i)) :=
  atStage f i.val (putCore f i z (x,D,0,w))

theorem emit_spec (i : Stage n) (z : Tape f) (a : ViewDraw f i) :
    atBit f i (trials (n+3)) (putCore f i z a) =
    emit f i z a.1 a.2.1 (later f i a.2.1 (idealBit f i a.1 (z.2.1.1.1 i) a.2.2.1)) := by
  rw [branch_end]
  simp only [emit,atStage,putCore,chunk]
  congr 2
  funext j
  by_cases h : j = i
  · subst j; simp
  simp only [h,if_false,update_of_ne h]

theorem core_game (t : Public f → Bool) (i : Stage n) :
    |prob f t (atBit f i (trials (n+3))) - prob f t (atStage f i.val)| ≤
      slackError (n+3) := by
  rw [prob,prob,refresh_core f i,refresh_core f i (fun z => accept (t (atStage f i.val z)))]
  apply avg_gap
  intro z
  let T := fun x D y => accept (t (emit f i z x D y))
  have h := later_gap f i (z.2.1.1.1 i) T (fun _ _ _ => hit_bounds _)
  have e (a : ViewDraw f i) : atStage f i.val (putCore f i z a) =
      emit f i z a.1 a.2.1 a.2.2.2 := rfl
  simp only [e,emit_spec,avg_pair (A:=Rows n) (B:=CoreSeed f i × Strip n × Vec (laterWidth f i)),
    avg_pair (A:=CoreSeed f i) (B:=Strip n × Vec (laterWidth f i)),
    avg_pair (A:=Strip n) (B:=Vec (laterWidth f i)),avg_const]
  exact h

end SSEID.Hill
end
