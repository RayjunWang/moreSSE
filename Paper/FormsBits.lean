import Paper.FormsSolver

/-! # Polynomial bit bounds for the reduction and the finite graph -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Forms
open Matrix WilliamsSSE.Paper.Routes
variable {α β : Type} {s n N H K g : ℕ}
  {X Y Z : Tuple (Option (Fin s)) n} {A U : Square n}
variable {x y a b r t : ℕ}

def Fits (x a : ℕ) := x ≤ 2^a

theorem count (x : ℕ) : Fits x x := x.lt_two_pow_self.le

theorem Fits.mul (u : Fits x a) (v : Fits y b) : Fits (x*y) (a+b) := by
  rw [Fits,pow_add]
  exact Nat.mul_le_mul u v

theorem Fits.pow (u : Fits x a) (n : ℕ) : Fits (x^n) (a*n) := by
  rw [Fits,pow_mul]
  exact Nat.pow_le_pow_left u n

theorem Fits.add (u : Fits x a) (v : Fits y b) : Fits (x+y) (a+b+1) := by
  have h : x ≤ 2^(a+b) := le_trans u (Nat.pow_le_pow_right (by decide) (by omega))
  have z : y ≤ 2^(a+b) := le_trans v (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Fits,pow_succ]
  omega

theorem oneBit : Fits 1 0 := le_rfl
theorem twoBit : Fits 2 1 := le_rfl
theorem eightBit : Fits 8 3 := le_rfl
theorem threeBit : Fits 3 2 := by unfold Fits;decide

def gridBits (s a : ℕ) := (1+s+a+1+1)
def traceBits (s a : ℕ) := s+(s+(a+a))
def dualBits (s a : ℕ) := 1+gridBits s (traceBits s a)*s
def workBits (s a : ℕ) := 0+(s+a)+1
def limitBits (s n a : ℕ) :=
  let c := workBits s a
  1+n+1+c+1+((s+s+dualBits s a)+(c+(2*n+c)))+1

theorem grid_size (s : ℕ) (x : Fits g a) : Fits (Lattice.gap s g) (gridBits s a) :=
  ((twoBit.mul (count s)).mul x).add twoBit

theorem dual_size (s : ℕ) (x : Fits g a) : Fits (inverseCap s g) (dualBits s a) :=
  twoBit.mul ((grid_size s ((count s).mul ((count s).mul (x.mul x)))).pow s)

theorem limit_size (s n : ℕ) (x : Fits g a) : Fits (limit s n g) (limitBits s n a) := by
  have c : Fits (work s g) (workBits s a) := oneBit.add ((count s).mul x)
  exact ((twoBit.add (count n)).add c).add ((((count s).mul (count s)).mul (dual_size s x)).mul
    (c.mul ((threeBit.pow n).mul c)))

def sizeBits (n r t : ℕ) := r+((n+1)+((3+r)*2*n+t))+1
def capBits (n a : ℕ) := 1+gridBits n a*n+(a+a)
def boxBits (s n a b : ℕ) := capBits n (sizeBits n (limitBits s n a) b)

theorem size_bits (n : ℕ) (u : Fits K r) (v : Fits H t) :
    Fits (sizeCap n K H) (sizeBits n r t) :=
  u.add ((count (n+1)).mul ((((eightBit.mul u).pow 2).pow n).mul v))

theorem cap_bits (n : ℕ) (u : Fits N r) : Fits (cap n N) (capBits n r) :=
  (twoBit.mul ((grid_size n u).pow n)).mul (u.mul u)

theorem box_bits (s n : ℕ) (u : Fits g a) (v : Fits H b) :
    Fits (box s n g H) (boxBits s n a b) :=
  cap_bits n (size_bits n (limit_size s n u) v)

def digitBits (a : ℕ) := 1+a+0+1
def tupleBits (s n a : ℕ) := digitBits a*(n*n*(s+1))
def labelBits (n a : ℕ) := digitBits a*(n*n)
def edgeBits (s n a : ℕ) :=
  tupleBits s n a+(tupleBits s n a+(labelBits n a+labelBits n a))

theorem digit_bound (h : Fits N a) : Fits (2*N+1) (digitBits a) :=
  (twoBit.mul h).add oneBit

theorem tuple_bound_bits (s n : ℕ) (h : Fits N a) : Fits (tuples s n N).length (tupleBits s n a) := by
  rw [tuples_size]
  exact (digit_bound h).pow _

theorem label_bound_bits (n : ℕ) (h : Fits N a) : Fits (squares n N).length (labelBits n a) := by
  rw [squares_size]
  exact (digit_bound h).pow _

end WilliamsSSE.Paper.Forms
