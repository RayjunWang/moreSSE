import Paper.LocalSolver

/-! # Bit size of the enlarged envelope for the two kinds of edges -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}
variable {a b r t c : ℕ}

def transitionBits (n r t : ℕ) := capBits n (sizeBits n r t)
def roomBits (n r a : ℕ) :=
  let f := transitionBits n r 1
  r+1+1+a+1+f+1+(n+(a+f))+1
def envelopeBits (n r a b : ℕ) :=
  1+b+1+transitionBits n r 1+1+capBits n (roomBits n r a)+1
def totalBits (s n a b c : ℕ) :=
  let r := limitBits s n c
  let e := envelopeBits n r a b
  e+transitionBits n r e+1

theorem transition_size (n : ℕ) (u : Forms.Fits K r) (v : Forms.Fits H t) :
    Forms.Fits (transition n K H) (transitionBits n r t) :=
  cap_bits n (size_bits n u v)

theorem room_size (n : ℕ) (u : Forms.Fits K r) (v : Forms.Fits d a) :
    Forms.Fits (room n K d) (roomBits n r a) := by
  have f := transition_size n u twoBit
  exact (((u.add twoBit).add v).add f).add ((count n).mul (v.mul f))

theorem envelope_size (n : ℕ) (u : Forms.Fits K r) (v : Forms.Fits d a) (t : Forms.Fits H b) :
    Forms.Fits (envelope n K d H) (envelopeBits n r a b) :=
  ((twoBit.add t).add (transition_size n u twoBit)).add (cap_bits n (room_size n u v))

theorem total_size (s n : ℕ) (u : Forms.Fits g c) (v : Forms.Fits d a) (t : Forms.Fits H b) :
    Forms.Fits (total n (limit s n g) d H) (totalBits s n a b c) := by
  have h := limit_size s n u
  have e := envelope_size n h v t
  exact e.add (transition_size n h e)

end WilliamsSSE.Paper.Local
