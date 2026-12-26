import Paper.TimeHigh

/-! # Removing one leading coefficient modulo the common modulus -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {N q k : ℕ} {h : 0 < N} {x y z : RingAt N}

theorem residue_dvd {i : Fin N} {u v : RingAt N}
    (p : x = (cap N : RingAt N)*u + tau N^i.val*v) (h : 0 < N) :
    (cap N : ℤ) ∣ aug h v - residue h x i := by
  have e := residue_mod h x i
  have w : jet N x i ⟨0,h⟩ = (cap N : ℤ)*jet N u i ⟨0,h⟩ + aug h v := by
    rw [p,← nsmul_eq_mul,map_add,map_nsmul,Matrix.add_apply,Matrix.smul_apply,nsmul_eq_mul,jet_coeff]
  rw [w] at e
  have t := e.dvd
  rw [add_sub_assoc] at t
  exact (dvd_add_right (dvd_mul_right _ _)).mp t

theorem High.remove {i : Fin N} (p : High i.val x) (h : 0 < N) :
    High (i.val+1) (x-(residue h x i : RingAt N)*tau N^i.val) := by
  obtain ⟨u,v,e⟩ := p
  obtain ⟨d,w⟩ := residue_dvd (i:=i) e h
  have q : tau N ∣ v-(residue h x i : RingAt N)-(cap N : RingAt N)*d := by
    rw [← aug_ideal h,map_sub,map_sub,map_natCast,map_mul,map_natCast,map_intCast,
      Int.cast_id,w,sub_self]
  obtain ⟨a,b⟩ := q
  refine ⟨u+tau N^i.val*d,a,?_⟩
  have hv : v = tau N*a+(cap N : RingAt N)*d+residue h x i := by
    rw [← b]; ring
  rw [pow_succ]
  nth_rw 1 [e]
  rw [hv]
  ring

theorem residue_vanish (i : Fin N) (e : i.val = 0) (p : aug h x = 0) :
    residue h x i = 0 := by
  have d : i = (⟨0,h⟩ : Fin N) := Fin.ext e
  rw [residue,d,jet_aug,p,Int.zero_emod,Int.toNat_zero]

end WilliamsSSE.Paper.Fast
end
