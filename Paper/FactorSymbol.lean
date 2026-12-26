import Paper.SymbolSkew
import Paper.DilationAction

/-! # A single symbol encoding a polynomial of residues -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]

theorem zero_left (x : R) : ds 0 x 1 = 1 := by
  have a := first (a:=(0:R)) (c:=0) (b:=x) (r:=1) (s:=1) (by simp) (by simp)
  simp [plus] at a
  exact a

theorem zero_right (x : R) : ds x 0 1 = 1 := by
  rw [skew (by simp : (1-x*0)*1=1),zero_left,inv_one]

theorem mapped {S : Type} [CommRing S] (φ : R →+* S) (a b r : R) :
    push φ (ds a b r) = ds (φ a) (φ b) (φ r) := by
  simp [ds,diagonal,swap,push_root]

def read (k : ℕ) (z : Z) := geometric (reduce k z * tau k) k

theorem inverts (k : ℕ) (z : Z) : (1-reduce k z * tau k) * read k z = 1 := by
  rw [read,geometric_one,mul_pow,tau_nil,mul_zero,sub_zero]

def price (k : ℕ) (z : Z) := ds (reduce k z) (tau k) (read k z)

theorem relative (h : 0 < k) (z : Z) : Relative (aug h) (price k z) := by
  have t := congrArg (aug h) (inverts k z)
  rw [map_mul,map_sub,map_one,map_mul,aug_zero,mul_zero,sub_zero,one_mul] at t
  exact ⟨ds_project (inverts _ _),by rw [price,mapped,aug_zero,t,zero_right]⟩

theorem read_down (h : n ≤ k) (z : Z) :
    downgrade h (read k z) = read n z := by
  apply reverse_unique _ (inverts n z)
  simpa only [map_mul,map_sub,map_one,downgrade_tau,downgrade_reduce] using
    congrArg (downgrade h) (inverts k z)

theorem lower (h : n ≤ k) (z : Z) :
    push (downgrade h) (price k z) = price n z := by
  rw [price,mapped,read_down,downgrade_tau,downgrade_reduce]
  rfl

theorem price_zero (k : ℕ) : price k 0 = 1 := by
  have e := inverts k 0
  rw [map_zero,zero_mul,sub_zero,one_mul] at e
  rw [price,e,map_zero,zero_left]

theorem price_plus (k : ℕ) (u v : Z) :
    price k (plus X u v) = price k u * price k v := by
  let a := reduce k u
  let b := reduce k v
  have z : reduce k (plus X u v) = plus (tau k) a b := by
    simp [plus,tau,a,b]
  have e := first (inverts k u) (inverts k v)
  have t : read k (plus X u v) = read k u * read k v := by
    apply reverse_unique (inverts k _)
    rw [z,mul_comm _ (tau k),plus_mul,mul_mul_mul_comm]
    rw [mul_comm (tau k) a,mul_comm (tau k) b,inverts,inverts,one_mul]
  rw [price,t,z]
  exact e

end WilliamsSSE.Paper.Factorial
end
