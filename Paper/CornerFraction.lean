import Paper.CornerSeries

/-! # Forgetting clearing exponents and comparing rational isomorphisms -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}

abbrev Fraction (e f : E) := Pair (⊤ : Subring E) 1 e f

def Pair.forget (p : Pair Λ z e f) : Fraction e f where
  forward := p.forward
  back := p.back
  src := p.src
  dst := p.dst
  left := p.left
  right := p.right
  start := ⟨0,Subring.mem_top _⟩
  finish := ⟨0,Subring.mem_top _⟩

def Pair.paste (p : Fraction e f) (q : Fraction f g) : Fraction e g :=
  p.join (fun _ => Commute.one_left _) q

def gap (p : Pair Λ z e f) (q : Fraction e f) : Fraction e e := p.forget.paste q.flip

theorem gap_eq (p : Pair Λ z e f) (q : Fraction e f) :
    (gap p q).forward*q.forward=p.forward ∧ q.back*(gap p q).back=p.back := by
  change p.forward*q.back*q.forward=p.forward ∧ q.back*(q.forward*p.back)=p.back
  rw [mul_assoc,q.right,p.src.dst,← mul_assoc,q.right,p.dst.src]
  exact ⟨rfl,rfl⟩

variable [Algebra ℚ E]
theorem gap_radical (O : Object Λ z e) (p : Pair Λ z e f) (q : Fraction e f)
    (i : ∀ x, x ∈ I ↔ π x=0) (a : π p.forward=π q.forward) :
    (gap p q).forward-e ∈ partOf I e := by
  refine ⟨(i _).mpr ?_,(gap p q).src.sub ⟨O.idemp,O.idemp⟩⟩
  change π (p.forward*q.back-e)=0
  rw [map_sub,map_mul,a,← map_mul,q.left,sub_self]

omit [Algebra ℚ E] in
theorem gap_twist (u : Loop O) (p : Pair Λ z e f) (q : Fraction e f) :
    (gap (p.adjust u) q).forward-e=twist u ((gap p q).forward-e) := by
  apply sub_eq_iff_eq_add'.mpr
  rw [twist_value _ ((gap p q).src.sub ⟨O.idemp,O.idemp⟩),add_sub_cancel]
  exact mul_assoc _ _ _

end WilliamsSSE.Paper.Corner
end
