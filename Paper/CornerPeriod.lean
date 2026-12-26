import Paper.CornerReduction

/-! # A return modulo any prescribed positive integer, with arbitrary spacing -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}

def Periodic (Λ : Subring E) (z : E) (m : ℕ) := ∀ k : ℕ,
  ∃ i j : ℕ, k ≤ j ∧ ∃ v ∈ Λ, z^i = z^(i+j) + m • v

theorem residue_sub (p : Forms.Integral Λ.toAddSubgroup o) (u : x ∈ Λ) (v : y ∈ Λ)
    (m : ℕ) : residue m o (x-y) = residue m o x - residue m o y := by
  funext i
  have w : entry o (x-y) i = entry o x i - entry o y i := by
    apply Int.cast_injective (α:=ℚ)
    rw [entry_eq p (Λ.sub_mem u v),Int.cast_sub,entry_eq p u,entry_eq p v,
      map_sub,Finsupp.sub_apply]
  simp only [residue,Pi.sub_apply,w,Int.cast_sub]

theorem modulo (p : Forms.Integral Λ.toAddSubgroup o) (t : 0 < m)
    (u : x ∈ Λ) (v : y ∈ Λ) (w : residue m o x = residue m o y) :
    ∃ a ∈ Λ, x=y+m • a := by
  let a := (m:ℚ)⁻¹ • (x-y)
  have eq : ((m:ℤ):ℚ) • a = x-y := by
    rw [Int.cast_natCast]
    exact smul_inv_smul₀ (by positivity) _
  have h : ((m:ℤ):ℚ) • a ∈ Λ := by rw [eq];exact Λ.sub_mem u v
  refine ⟨a,(mod_zero p (by omega : (m:ℤ) ≠ 0) h).mp ?_,?_⟩
  · rw [eq,Int.natAbs_natCast,residue_sub p u v,w,sub_self]
  rw [Int.cast_natCast,Nat.cast_smul_eq_nsmul] at eq
  rw [eq,add_sub_cancel]

theorem returns (p : Forms.Integral Λ.toAddSubgroup o) (t : 0 < m) (u : z ∈ Λ) :
    Periodic Λ z m := by
  let _ : NeZero m := ⟨t.ne'⟩
  intro k
  let f (i : ℕ) := residue m o (z^((k+1)*i))
  obtain ⟨i,j,g,e⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    obtain ⟨i,j,g,e⟩ := Finite.exists_ne_map_eq_of_infinite f
    rcases lt_or_gt_of_ne g with v|v
    · exact ⟨i,j,v,e⟩
    exact ⟨j,i,v,e.symm⟩
  have l := Nat.mul_le_mul_left (k+1) g
  rw [Nat.mul_succ] at l
  refine ⟨(k+1)*i,(k+1)*j-(k+1)*i,by omega,?_⟩
  rw [Nat.add_sub_of_le (by omega : (k+1)*i ≤ (k+1)*j)]
  exact modulo p t (Λ.pow_mem u _) (Λ.pow_mem u _) e

end WilliamsSSE.Paper.Corner
end
