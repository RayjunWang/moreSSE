import Paper.SourceTape

/-! # One revealed coordinate and its conditional history -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Finset
open scoped Classical
variable {X Y U V J : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype V] [Fintype J]
   {m n k d t : ℕ}
variable (f : Vec n → Vec n)
open Function

abbrev Draw (n : ℕ) := Vec n × Vec n × B

def getBit (i : Stage n) (j : Ix n) (z : Tape f) : Draw n :=
  (z.1 j,z.2.1.1.1 i j,z.2.2 j)

def setRow (r : Masks n) (i : Stage n) (j : Ix n) (v : Vec n) :=
  update r i (update (r i) j v)

def putBit (i : Stage n) (j : Ix n) (z : Tape f) (w : Draw n) : Tape f :=
  let (x,((r,d₀,d),p,y),b) := z
  (update x j w.1,((setRow r i j w.2.1,d₀,d),p,y),update b j w.2.2)

theorem refresh_bit (i : Stage n) (j : Ix n) (t : Tape f → ℚ) :
    avg t = avg (fun z => avg fun w => t (putBit f i j z w)) := by
  apply replace_avg (getBit f i j)
  · intro z y; simp [getBit,putBit,setRow]
  intro z y; simp [getBit,putBit,setRow]

def history (z : Tape f) (i : Stage n) (j : Ix n) (x : Vec n) : Vec i.val :=
  fun u => inner x (z.2.1.1.1 (Fin.castLE i.isLt.le u) j)

def injectBit (z : Tape f) (i : Stage n) (j : Ix n)
    (y : Vec n) (h : Vec i.val) (r : Vec n) (c : B) : Public f :=
  let (x,((R,d₀,d),_,q),_) := z
  ((setRow R i j r,d₀,d),
    toe d₀ (Codec.fields (trials (n+3)) (Equiv.refl _) (update (f ∘ x) j y)),
    fun l =>
      if a : l.val < i.val then later f l (d l) (update (rawBit x (R l)) j (h ⟨l.val,a⟩))
      else if l = i then later f l (d l) (update (bitMix f z i j.val) j c)
      else q l)

def query (t : Public f → Bool) (z : Tape f) (i : Stage n) (j : Ix n) : Dist n i.val :=
  fun y h r c => t (injectBit f z i j y h r c)

theorem gate_bit (i : Stage n) (j : Ix n) (z : Tape f) (w : Draw n)
    (c : ℕ) (a : j.val ≤ c) (b : c ≤ j.val+1) :
    bitMix f (putBit f i j z w) i c =
      update (bitMix f z i j.val) j (if j.val < c then ideal f i w.1 (inner w.1 w.2.1) w.2.2
        else inner w.1 w.2.1) := by
  funext l
  by_cases u : l = j
  · subst l; simp [bitMix,putBit,setRow,idealBit,rawBit]
  have h : l.val ≠ j.val := fun t => u (Fin.ext t)
  have v : l.val < c ↔ l.val < j.val := by omega
  simp [bitMix,putBit,setRow,idealBit,rawBit,u,v]

theorem input_update (x : Rows n) (j : Ix n) (y : Vec n) :
    f ∘ update x j y = update (f ∘ x) j (f y) := by
  funext l
  by_cases t : l = j <;> simp [t]

theorem past_update (x r : Rows n) (j : Ix n) (y : Vec n) :
    rawBit (update x j y) r = update (rawBit x r) j (inner y (r j)) := by
  funext l
  by_cases t : l = j <;> simp [t,rawBit]

end SSEID.Hill
end
