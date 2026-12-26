import Paper.CornerCap
import Paper.CornerDense

/-! # One finite list of integral units, with polynomial-size addresses -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s : ℕ} {o : Module.Basis (Fin s) ℚ E}
open Module WilliamsSSE.Lattice
variable {K : Submodule ℚ E} {H B r : ℕ}

def samples (O : Object Λ z e) (o : Basis (Fin s) ℚ E) (I : Ideal E) (B : ℕ) :=
  {u : Loop O | dev u ∈ I ∧ dev u ∈ Λ ∧ limited o B (dev u)}

def sample_id (o : Basis (Fin s) ℚ E) (B : ℕ) (u : Loop O) :=
  Address.save B (Equiv.refl (Fin s)) (entry o (dev u))

theorem read_entry (p : Forms.Integral Λ.toAddSubgroup o) (q : x ∈ Λ) (l : limited o B x)
    (i : Fin s) :
    ((Address.cell (Equiv.refl (Fin s)) (Address.save B (Equiv.refl (Fin s)) (entry o x)) i):ℚ)
      = o.repr x i := by
  have r (i : Fin s) : |entry o x i| ≤ (B:ℤ) := by
    have h := l i
    rw [← entry_eq p q] at h
    exact_mod_cast h
  rw [Address.cell_read _ _ r,entry_eq p q]

theorem sample_bound (p : Forms.Integral Λ.toAddSubgroup o)
    (O : Object Λ z e) (I : Ideal E) (B : ℕ) :
    Finite (samples O o I B) ∧ Nat.card (samples O o I B) ≤ (2*B+1)^s := by
  let f : samples O o I B → Address.Box s B := fun u => sample_id o B u.val
  have i : Function.Injective f := by
    intro u v h
    apply Subtype.ext
    apply Loop.ext
    suffices z : dev u.val=dev v.val from sub_left_inj.mp z
    apply o.repr.injective
    ext j
    have l : (Address.cell (Equiv.refl (Fin s)) (f u) j:ℚ) = o.repr (dev u.val) j :=
      read_entry p u.property.2.1 u.property.2.2 _
    rw [← l,h]
    exact read_entry p v.property.2.1 v.property.2.2 _
  let _ := Finite.of_injective f i
  exact ⟨inferInstance,(Nat.card_le_card_of_injective f i).trans (Nat.card_fin _).le⟩

theorem kernel_sample (r : Reduction Λ Ω π z h) (a : ∀ x ∈ I, π x = 0)
    (p : u ∈ samples O o I B) :
    Cleared Λ z 0 u.val.forward u.val.back ∧ π u.val.forward = π e := by
  obtain ⟨v,l,t⟩ := r.principal O (dev_arrow u) (a _ p.1) (At.integral p.2.1)
  have eq : v=u := Loop.ext (sub_left_inj.mp l)
  subst v
  have m := a _ p.1
  rw [dev,map_sub,sub_eq_zero] at m
  exact ⟨by simpa using t,m⟩

end WilliamsSSE.Paper.Corner
end
