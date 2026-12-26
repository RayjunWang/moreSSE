import Paper.FactorTwo

/-! # Explicit determinant-one lifts of the labels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Factorial
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
variable (a : SG.Vector N)
open Williams.Congruence

def torus (a : SG.Vector N) :=
  (east 1 * south (-1) * east 1) * (south (invF a) * east (-f a) * south (invF a))

def start (a : SG.Vector N) :=
  south (-q a) * east (-x a) * south X * east (p a)

def pair (a : SG.Vector N) := start a * torus a

theorem inverse_diag {b r : R} (h : b*r=1) :
    (diagonal b r)⁻¹ = (root 0 1 1 * root 1 0 (-1) * root 0 1 1) *
      (root 1 0 r * root 0 1 (-b) * root 1 0 r) := by
  rw [Symbols.diagonal,mul_inv_rev,swap_neg _ _ 1 1,inv_inv,← swap_neg,
    swap_alt (by decide : (0:ℕ) ≠ 1) (by rw [neg_mul_neg,h] : (-b)*(-r)=1),neg_neg]
  rfl

theorem pair_lift :
    Saturation.Lift Rotation.ids (price (N+1) (x a)) (pair a) := by
  have e := fun z => east_lift z (N+1)
  have t := fun z => south_lift z (N+1)
  have h := (((t (-q a)).mul (e (-x a))).mul (t X)).mul (e (p a))
  have d := (((e 1).mul (t (-1))).mul (e 1)).mul
    (((t (invF a)).mul (e (-f a))).mul (t (invF a)))
  rw [price,ds,inverse_diag (inverts _ _)]
  simpa only [pair,start,torus,f,map_neg,map_sub,map_one,map_mul,
    p_low,q_low,invF_low,tau] using h.mul d

theorem start_size (hn : 0 < N) : Good (3*N) (4*cost N+3) (start a) := by
  have u := south_ok (z:=-q a) (n:=N) (by rw [natDegree_neg]; exact clip_degree _ _)
    (q_size a).neg
  have v := east_ok (z:=-x a) (n:=N-1) (by rw [natDegree_neg]; exact clip_degree _ _)
    (x_size a).neg
  have w := south_ok (z:=X) (n:=1) (natDegree_X.le)
    (Small.variableX.bigger (Nat.zero_le (cost N)))
  have t := east_ok (clip_degree N _) (p_size a)
  exact (((u.mul v).mul w).mul t).lower (by omega) (by omega)

theorem torus_size (hn : 0 < N) : Good (3*N) (3*cost N+5) (torus a) := by
  have u := east_ok (n:=0) (z:=1) (by simp) (Small.one 0)
  have v := south_ok (n:=0) (z:=-1) (by simp) (Small.one 0).neg
  have w := south_ok (clip_degree N _) (invF_size a)
  have t := east_ok (z:=-f a) (n:=N) (by rw [natDegree_neg]; exact f_degree a hn)
    (f_size a).neg
  exact (((u.mul v).mul u).mul ((w.mul t).mul w)).lower (by omega) (by omega)

theorem pair_size (hn : 0 < N) : Good (6*N) (7*cost N+9) (pair a) :=
  ((start_size a hn).mul (torus_size a hn)).lower (by omega) (by omega)

end WilliamsSSE.Paper.Factorial
end
