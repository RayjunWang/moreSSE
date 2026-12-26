import Paper.ThetaFactorization

/-! # Repeated and non-coprime factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Theta
open Williams WilliamsSSE.Bridge Polynomial Finset
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence Matrix
open Williams.Congruence.Slots Williams.Restriction.Truncation
open WilliamsSSE.Rotation
open Williams.Layer Williams.PositiveDelay
open Renewal _root_.WilliamsSSE.Paper.Dilation Dilation.Scalar Layers
variable {k c m N : ℕ} {f u v a g : Z}

def Invertible (f u : Z) : Prop := ∃ v a : Z, u*v=1+a*f

theorem of_bijective (h : Function.Bijective (times (Renewal.red f u))) :
    Invertible f u := by
  obtain ⟨x,hx⟩ := h.surjective 1
  obtain ⟨v,rfl⟩ := Renewal.surjective f x
  have q : Renewal.red f (u*v-1)=0 := by
    rw [times_apply] at hx
    rw [map_sub,map_one,map_mul,hx,sub_self]
  obtain ⟨a,e⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp q)
  exact ⟨v,a,by rw [mul_comm a,← e];abel⟩

theorem Invertible.bijective (p : Invertible f u) :
    Function.Bijective (times (Renewal.red f u)) := by
  obtain ⟨_,_,e⟩ := p
  exact unit e

theorem Invertible.factors (p : Invertible (f*g) u) : Invertible f u ∧ Invertible g u := by
  obtain ⟨v,a,e⟩ := p
  exact ⟨⟨v,a*g,pair_left e⟩,⟨v,a*f,pair_right e⟩⟩

theorem based_pow (p : f.coeff 0=1) (m : ℕ) : (f^m).coeff 0=1 := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ];exact based_mul ih p

theorem add (hn : 0 < N) (p : f.coeff 0=1) (q : g.coeff 0=1) (e : Invertible (f*g) u) :
    theta N (based_mul p q) u=theta N p u+theta N q u := by
  obtain ⟨_,_,w⟩ := e
  exact product hn p q w

theorem congr (e : f=g) (p : f.coeff 0=1) (q : g.coeff 0=1) :
    theta N p u=theta N q u := by subst g;rfl

theorem power (hn : 0 < N) (p : f.coeff 0=1) (e : Invertible (f^m) u) :
    theta N (based_pow p m) u=m • theta N p u := by
  induction m with
  | zero =>
    have r : Invertible (f^0*f^0) u := by simpa using e
    have z := add hn (based_pow p 0) (based_pow p 0) r
    have j : f^0=f^0*f^0 := by simp
    rw [zero_smul]
    exact (add_left_cancel ((add_zero _).trans
      ((congr j (based_pow p 0) _).trans z))).symm
  | succ m ih =>
    rw [pow_succ] at e
    rw [congr (pow_succ f m) (based_pow p _) (based_mul (based_pow p m) p),
      add hn (based_pow p m) p e,ih e.factors.1,add_smul,one_smul]


end WilliamsSSE.Paper.Theta
end
