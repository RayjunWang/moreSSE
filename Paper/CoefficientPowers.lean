import Paper.CoefficientDescent

/-! # The diagonal power vanishes when its infinitesimal entry vanishes -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}

theorem tracks_map (h : Tracks η α u m) (e : project (push f u)=1) :
    f ((m:R)*η)=0 := by
  have v := h.moves (single α.2 1) (fun _ => rfl)
  have t := congrFun (push_action f u (single α.2 1)) α.1
  rw [e,Equiv.Perm.one_apply,Function.comp_apply,Function.comp_apply,v,map_add] at t
  exact (add_left_cancel (t.symm.trans (add_zero _).symm))

theorem root_power {q : St S →* J} (h : f ((m:R)*η)=0) (ij : i ≠ j) :
    q (push f (root i j η))^m=1 := by
  rw [← map_zpow,← map_zpow,← rint ij,push_root,h,rzero ij,map_one]

theorem diagonal_power (d : Data t η) (s : g (top η t)=1) (ij : i ≠ j)
    (x : g (root i j η)^m=1) (y : g (root j i η)^m=1) :
    g (torus i j η)^m=1 := by
  have a := (t_fixed ij ij.symm d.small d.small).map g
  have b := ((t_fixed ij ij d.small d.small).map g).inv_right
  have c := (root_root d s ij.symm ij).inv_right
  have u := congrArg g (const_opp ij d.small)
  rw [rneg ij (1:R),rneg ij η,map_mul,map_mul,map_inv,map_mul,map_mul,map_inv] at u
  have v := congrArg (fun z => z^m) u
  rw [(c.mul_left b).mul_zpow,a.symm.mul_zpow,inv_zpow,x,y,one_mul,inv_one,mul_one] at v
  have h : (g (root i j 1))⁻¹ * g (root j i η) * g (root i j 1) =
      MulAut.conj (g (root i j 1))⁻¹ (g (root j i η)) := by
    rw [MulAut.conj_apply,inv_inv]
  rw [h,← map_zpow,y,map_one] at v
  exact v.symm

theorem basis_power (d : Data t η) (q : St S →* J)
    (s : q (push f (top η t))=1) (e : f ((m:R)*η)=0) (v : α ≠ (p,p)) :
    q (push f (basis η p α))^m=1 := by
  obtain ⟨i,j⟩ := α
  simp only [basis]
  split
  · next z =>
      subst j
      have ip : i ≠ p := fun a => v (by rw [a])
      have a : f ((m:R)* -η)=0 := by rw [mul_neg,map_neg,e,neg_zero]
      exact diagonal_power (g:=q.comp (push f)) d.neg (neg_top d s) ip
        (root_power a ip) (root_power a ip.symm)
  · next ne => exact root_power e ne

end WilliamsSSE.Paper.Coefficients
end
