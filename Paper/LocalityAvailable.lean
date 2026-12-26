import Paper.LocalityIdeal

/-! # Multiplication of changes realizes addition of the higher coefficients -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}
variable {F G : Matrix I I (Jet (N+1))} {x : Jet (N+1)}

structure Available (F : Matrix I I (Jet (N+1))) : Prop where
  thick : Thick F
  get : ∃ U : Matrix I I Z, Deep N U ∧
    (Truncation.reduce ((N+1)+(N+1))).mapMatrix U = 1 + F

theorem Available.zero : Available (0 : Matrix I I (Jet (N+1))) :=
  ⟨.zero,1,.one,by rw [map_one,add_zero]⟩

theorem Available.add (p : Available F) (q : Available G) : Available (F+G) := by
  obtain ⟨U,a,h⟩ := p.get
  obtain ⟨V,b,t⟩ := q.get
  refine ⟨p.thick.add q.thick,U*V,a.mul b,?_⟩
  rw [map_mul,h,t,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,p.thick.kill q.thick,
    add_zero,Matrix.one_mul]
  exact add_assoc _ _ _

theorem Available.sum {α : Type} {s : Finset α} {f : α → Matrix I I (Jet (N+1))}
    (a : ∀ i ∈ s, Available (f i)) : Available (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact (a x (Finset.mem_insert_self _ _)).add
      (ih fun i h => a i (Finset.mem_insert_of_mem h))

theorem transformed (l : C*D=1) (r : D*C=1) (w : StableWord (cm C))
    (h : Steps N U) : Deep N (cm D*U*cm C) := by
  induction h with
  | empty => rw [Matrix.mul_one,const_mul r]; exact .one
  | mono i j t z d h => exact .shear C D l r w i j t z d h
  | @join A B _ _ ha hb =>
    have e : cm D*A*cm C*(cm D*B*cm C) = cm D*(A*B)*cm C := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (cm C) (cm D),const_mul l,Matrix.one_mul]
    rw [← e]
    exact ha.mul hb

end WilliamsSSE.Paper.Locality
end
