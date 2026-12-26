import Paper.SymbolSkew

/-! # Diagonal factors and their action on arbitrary roots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type*} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}

def H (i j : ℕ) (f r : R) := swap i j f r * swap i j (-1) (-1)

def weight (i j : ℕ) (f r : R) (k : ℕ) := if k=i then f else if k=j then r else 1

theorem weight_inv (e : f*r=1) (i j k : ℕ) :
    weight i j f r k * weight i j r f k = 1 := by
  unfold weight
  split
  · exact e
  split
  · exact (mul_comm ..).trans e
  exact one_mul _

theorem diagonal_apply (ij : i ≠ j) (e : f*r=1) (v : Vec R) (k : ℕ) :
    project (H i j f r) v k = weight i j f r k * v k := by
  rw [H,map_mul,Equiv.Perm.mul_apply,weight]
  by_cases a : k=i
  · subst k
    rw [swap_left ij e,swap_right ij minus_sq,neg_neg,one_mul,if_pos rfl]
  by_cases b : k=j
  · subst k
    rw [swap_right ij e,swap_left ij minus_sq,if_neg a,if_pos rfl,neg_one_mul,neg_mul_neg]
  rw [swap_away ij (Ne.symm a) (Ne.symm b),swap_away ij (Ne.symm a) (Ne.symm b),if_neg a,if_neg b,one_mul]

theorem torus_shift (ij : i ≠ j) (kl : k ≠ l) (e : f*r=1) (x : R) :
    H i j f r * root k l x =
      root k l (weight i j f r k*x*weight i j r f l) * H i j f r := by
  apply sends kl kl
  · funext n
    rw [diagonal_apply ij e]
    by_cases q : n=k
    · subst n;rw [single_eq,single_eq]
    rw [single_ne (Ne.symm q),single_ne (Ne.symm q),mul_zero]
  intro v
  rw [diagonal_apply ij e,mul_right_comm,weight_inv e,one_mul]

theorem extend_eq {G : Type*} [Group G] {x y z : G} (e : x*y=z) (w : G) :
    x*(y*w)=z*w := by rw [← mul_assoc,e]

theorem exchange {G : Type*} [Group G] {x y z : G} (e : x*y=z*x) (w : G) :
    x*(y*w)=z*(x*w) := by rw [← mul_assoc,e,mul_assoc]

end WilliamsSSE.Paper.TriangleSymbol
end
