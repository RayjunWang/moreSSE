import Paper.EulerCancel

/-! # First possibly nonzero coefficient of a parameter -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Euler
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Symbols (plus plus_mul)
open Residues Finset
variable {m n i j l : ℕ}
variable {x y z : A m}

variable {a b : Part y} {r s : ℤ}

def Deep (j : ℕ) (a : Part y) := T m^j ∣ a.val
def Begins (j : ℕ) (a : Part y) (r : ℤ) := ∃ x, a.val=T m^j*x ∧ ev m x=r

theorem Begins.unique (h : j ≤ m) (v : Begins j a r) (w : Begins j a s) : r=s := by
  obtain ⟨x,u,rfl⟩ := v
  obtain ⟨z,t,rfl⟩ := w
  exact initial_unique h (u.symm.trans t)

theorem Begins.deep (v : Begins j a r) : Deep j a := by
  obtain ⟨x,e,_⟩ := v
  exact ⟨x,e⟩

theorem Deep.first (v : Deep j a) : ∃ r, Begins j a r := by
  obtain ⟨x,e⟩ := v
  exact ⟨ev m x,x,e,rfl⟩

theorem zero_iff : Begins j a 0 ↔ Deep (j+1) a := by
  constructor
  · rintro ⟨x,e,u⟩
    obtain ⟨b,f⟩ := (aug_ideal _ _).mp u
    exact ⟨b, by rw [e,f,pow_succ,mul_assoc]⟩
  rintro ⟨b,e⟩
  exact ⟨T m*b,by rw [e,pow_succ,mul_assoc],by rw [map_mul,ev,T,aug_zero,zero_mul]⟩

theorem Begins.add (v : Begins j a r) (w : Begins j b s) : Begins j (a+b) (r+s) := by
  obtain ⟨x,e,rfl⟩ := v
  obtain ⟨z,t,rfl⟩ := w
  refine ⟨x+z*(1-y*a.val),?_,?_⟩
  · rw [Part.val_add,plus,e,t,mul_add,mul_assoc]
  rw [map_add,map_mul,map_sub,map_mul,a.clean,mul_zero,sub_zero,map_one,mul_one]

theorem inv_clean (a : Part y) : ev m (Residues.inv a.val y)=1 := by
  have t := congrArg (ev m) a.ok.unit
  rwa [map_mul,map_sub,map_mul,a.clean,zero_mul,sub_zero,map_one,one_mul] at t

theorem Begins.neg (v : Begins j a r) : Begins j (-a) (-r) := by
  obtain ⟨x,e,rfl⟩ := v
  refine ⟨-x*Residues.inv a.val y,?_,?_⟩
  · rw [Part.val_neg,e];ring
  rw [map_mul,map_neg,inv_clean,mul_one]

theorem begins_zero (j : ℕ) : Begins j (0:Part y) 0 :=
  ⟨0,(mul_zero _).symm,map_zero _⟩

theorem Begins.smul (v : Begins j a r) (k : ℤ) : Begins j (k • a) (k*r) := by
  induction k using Int.induction_on with
  | zero => rw [zero_smul,zero_mul];exact begins_zero j
  | succ k ih =>
    rw [add_smul,one_smul,add_mul,one_mul]
    exact ih.add v
  | pred k ih =>
    rw [sub_smul,one_smul,sub_mul,one_mul,sub_eq_add_neg,sub_eq_add_neg]
    exact ih.add v.neg

end WilliamsSSE.Paper.Euler
end
