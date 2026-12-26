import Paper.CornerTorus

/-! # The action of integral units on a rational deviation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

omit [Algebra ℚ E] in
def twist (u : Loop O) (x : E) := dev u + x + dev u*x

omit [Algebra ℚ E] in
theorem twist_value (u : Loop O) (p : Arrow e e x) :
    e+twist u x=u.val.forward*(e+x) := by
  rw [twist,dev,sub_mul,p.src,mul_add,u.val.src.dst]
  abel

omit [Algebra ℚ E] in
theorem twist_join (u v : Loop O) (x : E) :
    twist (u*v) x=twist v (twist u x) := by
  simp only [twist,dev_mul,add_mul,mul_add,mul_assoc]
  abel

omit [Algebra ℚ E] in
theorem twist_one (x : E) : twist (1:Loop O) x=x := by simp [twist,dev_one]

theorem twist_residual {d : E}
    (l : x ∈ partOf I e) (m : y ∈ partOf I e)
    (w : d ∈ I^k) (q : dev u-d ∈ I^(k+1)) (t : x-y+d ∈ partOf I e) :
    twist u x-(y+(x-y+d)) ∈ partOf (I^(k+1)) e := by
  have a : dev u ∈ I^k := by simpa using (I^k).add_mem (lower q) w
  have b : dev u*x ∈ I^(k+1) := by
    rw [Submodule.pow_succ]
    exact Ideal.mul_mem_mul a l.1
  refine ⟨?_,?_⟩
  · rw [twist,show dev u+x+dev u*x-(y+(x-y+d))=dev u-d+dev u*x by abel]
    exact (I^(k+1)).add_mem q b
  exact (((dev_arrow u).add l.2).add ((dev_arrow u).mul l.2)).sub (m.2.add t.2)

end WilliamsSSE.Paper.Corner
end
