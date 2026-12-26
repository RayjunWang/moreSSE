import Paper.BlockSource

/-! # Experiments on a common independent tape -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable (f : Vec n → Vec n)
open Function

theorem replace_avg [Nonempty Y] (get : X → Y) (put : X → Y → X)
    (a : ∀ x y, get (put x y) = y) (b : ∀ x y, put (put x y) (get x) = x)
    (t : X → ℚ) :
    avg t = avg (fun x => avg (fun y => t (put x y))) := by
  let E : X × Y ≃ X × Y := {
    toFun := fun z => (put z.1 z.2,get z.1)
    invFun := fun z => (put z.1 z.2,get z.1)
    left_inv := by rintro ⟨x,y⟩;simp only [a,b]
    right_inv := by rintro ⟨x,y⟩;simp only [a,b] }
  have q := avg_perm E (fun z => t z.1)
  rw [avg_pair,avg_pair (fun z => t z.1)] at q
  simp only [avg_const] at q
  exact q.symm

abbrev Tape := Rows n × Public f × Strip n

def chunk (z : Tape f) (i : Stage n) (v : Strip n) : Public f :=
  let (x,(a,y),_) := z
  (a, head f a.2.1 x,fun j =>
    if j.val < i.val then later f j (a.2.2 j) (rawBit x (a.1 j))
    else if j = i then later f j (a.2.2 j) v else y.2 j)

def atStage (j : ℕ) (z : Tape f) : Public f :=
  let (x,(a,y),_) := z
  (a,head f a.2.1 x,fun i =>
    if i.val < j then later f i (a.2.2 i) (rawBit x (a.1 i)) else y.2 i)

def bitMix (z : Tape f) (i : Stage n) (l : ℕ) : Strip n :=
  fun j => if j.val < l then idealBit f i z.1 (z.2.1.1.1 i) z.2.2 j
    else rawBit z.1 (z.2.1.1.1 i) j

def atBit (i : Stage n) (l : ℕ) (z : Tape f) :=
  chunk f z i (bitMix f z i l)

theorem branch_start (i : Stage n) (z : Tape f) :
    atBit f i 0 z = atStage f (i.val+1) z := by
  rcases z with ⟨x,⟨a,y⟩,b⟩
  simp only [atBit,chunk,atStage]
  congr 2
  funext j
  by_cases e : j = i
  · subst j; simp
    rfl
  by_cases h : j.val < i.val
  · simp [h,show j.val < i.val+1 by omega]
  have u : j.val ≠ i.val := fun he => e (Fin.ext he)
  have q : ¬j.val < i.val+1 := by omega
  simp only [if_neg h,if_neg e,if_neg q]

theorem branch_end (i : Stage n) (z : Tape f) :
    atBit f i (trials (n+3)) z =
      chunk f z i (idealBit f i z.1 (z.2.1.1.1 i) z.2.2) := by
  unfold atBit
  congr 1
  funext j
  exact if_pos j.isLt

def prob (t : Public f → Bool) (F : Tape f → Public f) :=
  avg (fun z => accept (t (F z)))

theorem from_uniform (t : Public f → Bool) :
    prob f t (fun z => z.2.1) = avg (fun y => accept (t y)) := by
  rw [prob,avg_pair]
  simp only [avg_pair (fun z : Public f × Strip n => accept (t z.1)),avg_const]

theorem from_seed (t : Public f → Bool) :
    prob f t (atStage f (n+2)) = avg (fun z => accept (t (generate f z))) := by
  have h (z : Tape f) : atStage f (n+2) z = generate f (z.1,z.2.1.1) := by
    simp only [atStage,generate,Fin.isLt,if_true]
  rw [prob,avg_pair,avg_pair (fun z => accept (t (generate f z)))]
  apply avg_congr
  intro x
  simp only [h]
  rw [avg_pair]
  simp only [avg_const]
  rw [avg_pair]
  simp only [avg_const]

end SSEID.Hill
end
