import Paper.CoefficientDescent

/-! # Projection and dual action modulo an ideal -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}

theorem acts_mod (h : push f z=1) (v : Vec R) (i : ℕ) :
    f (project z v i) = f (v i) := by
  have e := congrFun (push_action f z v) i
  rw [h,map_one] at e
  exact e.symm

theorem scale (z : St R) (a : R) (v : Vec R) :
    project z (fun i => a*v i) = fun i => a*project z v i := by
  obtain ⟨_,h⟩ := word z
  induction h generalizing v with
  | one => rw [map_one];rfl
  | @root i j ij x =>
    change project (root i j x) _ = fun k => a * project (root i j x) v k
    rw [project_root ij,project_root ij]
    funext k
    by_cases e : i=k
    · subst k;rw [transv_eq,transv_eq];ring
    rw [transv_ne e,transv_ne e]
  | mul _ _ ih jk =>
    rw [map_mul,Equiv.Perm.mul_apply,jk,ih]
    rfl

theorem fixed_column (h : push f z=1) (ann : ∀ x, f x=0 → a*x=0) (i : ℕ) :
    project z (single i a) = single i a := by
  have e : single i a = fun j => a*single i 1 j := by
    funext j;by_cases v : j=i <;> simp [single,v]
  rw [e,scale]
  funext j
  exact sub_eq_zero.mp (by
    rw [← mul_sub]
    exact ann _ (by rw [map_sub,acts_mod h,sub_self]))

theorem row_mod {L : List ℕ} {D : Op R}
    (hn : L.Nodup) (jm : j ∈ L)
    (pair : ∀ x y, dot L (project z x) (D y) = dot L x y)
    (h : push f z=1) (v : Vec R) (i : ℕ) (im : i ∈ L)
    (e : v=single j (-1)) : f (D v i)=f (v i) := by
  obtain ⟨x,hx⟩ := (project z).surjective (single i 1)
  have w := pair x v
  rw [hx,dot_single hn im,one_mul,dot_symm L x,e,dot_single hn jm] at w
  have t := acts_mod h x j
  rw [hx] at t
  rw [e,w,map_mul,← t]
  by_cases u : i=j <;> simp [single,u,Ne.symm]

theorem comm_bracket {x y z d : G}
    (a : Commute z x) (b : z*y=y*d*z) (e : Commute d x) :
    Commute z (bracket x y) := by
  have u : MulAut.conj z x=x := by rw [MulAut.conj_apply,a.eq,mul_inv_cancel_right]
  have v : MulAut.conj z y=y*d := by rw [MulAut.conj_apply,b,mul_inv_cancel_right]
  change z*bracket x y=bracket x y*z
  apply mul_inv_eq_iff_eq_mul.mp
  change MulAut.conj z (bracket x y) = _
  rw [bracket,map_mul,map_mul,map_inv,map_mul,u,v,mul_assoc y,e.eq,← mul_assoc y,
    ← mul_assoc x,mul_inv_rev (y*x) d,← mul_assoc,mul_inv_cancel_right]

end WilliamsSSE.Paper.Coefficients
end
