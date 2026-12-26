import Paper.StablePivot
import Paper.StableScalar

/-! # The ambient time, pivot and projection all have polynomial bit length -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Matrix WilliamsSSE.Filtered Williams.PositiveDelay
open WilliamsSSE.Linear (Height)
variable {I J Z : Type} [Fintype I] [Fintype J] {m n q k r d a b : ℕ}
  {X : Matrix I J ℤ} {Y : Matrix J I ℤ}
variable [DecidableEq J] [PartialOrder Z] {A : Matrix J J ℤ} {l : J → Z}
  {h : Allowed l l (A^q)} {P : algebra A l}

def mulBits (s a b : ℕ) := s+(a+b)

omit [DecidableEq J] [Fintype I] in
theorem multiply {K : Type} {Y : Matrix J K ℤ} (u : Height X (2^a)) (v : Height Y (2^b)) :
    Height (X*Y) (2^mulBits (Fintype.card J) a b) :=
  (u.mul v le_rfl).mono ((Forms.count _).mul
    ((show Forms.Fits (2^a) a from le_rfl).mul (show Forms.Fits (2^b) b from le_rfl)))

def powerBits (s a k : ℕ) := (s+a+0+1)*k

theorem power (h : Height A (2^a)) (k : ℕ) :
    Height (A^k) (2^powerBits (Fintype.card J) a k) :=
  (h.power le_rfl k).mono ((((Forms.count _).mul (show Forms.Fits (2^a) a from le_rfl)).add
    Forms.oneBit).pow k)

def minorBits (s a : ℕ) :=
  let n := s*s+1
  (s+powerBits s a (n+n+1))*s

def inverseBits (s a : ℕ) :=
  let n := s*s+1
  let w := Pivot.inverseBits s (powerBits s a (n+n+1))
  mulBits s (mulBits s (powerBits s a n) w) (powerBits s a n)

def projectionBits (s a : ℕ) := mulBits s a (inverseBits s a)

theorem Projection.bounds (p : Projection (period h) P (length J)) (v : 0<q)
    (u : Height A (2^a)) :
    let r := Fintype.card J
    ∃ d : ℕ, 0<d ∧ Forms.Fits d (minorBits r a) ∧
      (∃ Y, up Y=d • P.val ∧ Height Y (2^projectionBits r a)) ∧
      ∃ x ∈ adjoin (embed A l).range p, clock (period h) P*x=d^q • (1:algebra A l) := by
  intro r
  obtain ⟨Y,d,g,e,l₁,t⟩ := positive_pivot (power u (exponent J))
  obtain ⟨H,s,_,rfl⟩ := p.step_inverse v e
  refine ⟨d,g,t,⟨A*(A^length J*Y*A^length J),by rw [map_mul,s],?_⟩,p.denominator v e⟩
  exact multiply u (multiply (multiply (power u (length J)) l₁) (power u (length J)))

end WilliamsSSE.Paper.StableOrder
end
