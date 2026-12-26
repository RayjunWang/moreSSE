import Paper.CornerTwist

/-! # Bounded deviation after correction through successive powers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order Module
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f g x y z t : E} {n m k j h : ℕ} {π : E →+* F}
variable {O : Object Λ z e} {u v : Loop O} {I : Ideal E}
  {P : Subgroup (Loop O)}
variable [Algebra ℚ E] {s H B r L : ℕ} {o : Basis (Fin s) ℚ E}

def Steps (Λ : Subring E) (o : Basis (Fin s) ℚ E) (I : Ideal E) (e : E)
    (P : Subgroup (Loop O)) (H h : ℕ) :=
  ∀ k, ∀ p : 1≤k, k<h → ∀ x ∈ partOf (I^k) e,
    ∃ y ∈ represented P I p, Rounded Λ o I e H (x+y)

theorem descend (p : x ∈ partOf I e) (w : Steps Λ o I e P H h)
    (d : j<h) : ∃ u ∈ P, ∃ y, Rounded Λ o I e (j*H) y ∧
      twist u x-y ∈ partOf (I^(j+1)) e := by
  induction j with
  | zero =>
    refine ⟨1,P.one_mem,0,Rounded.zero,?_⟩
    rwa [twist_one,sub_zero,Submodule.pow_one]
  | succ j ih =>
    obtain ⟨u,a,y,c,r⟩ := ih (by omega)
    obtain ⟨b,hb,l⟩ := w _ (by omega : 1≤j+1) d _ r
    obtain ⟨m,v,f,t⟩ := hb
    have r₀ : twist u x-y ∈ partOf I e :=
      ⟨Ideal.pow_le_self (Nat.succ_ne_zero _) r.1,r.2⟩
    have k : twist u x ∈ partOf I e := by
      simpa using (partOf I e).add_mem r₀ c.member
    refine ⟨u*v,P.mul_mem a f,y+(twist u x-y+b),?_,?_⟩
    · rw [Nat.succ_mul]
      exact c.add l
    rw [twist_join]
    exact twist_residual k c.member m t l.member

theorem descend_all (p : x ∈ partOf I e) (w : Steps Λ o I e P H h)
    (d : 0<h) (q : I^h=⊥) : ∃ u ∈ P, Rounded Λ o I e (h*H) (twist u x) := by
  obtain ⟨u,a,y,c,r⟩ := descend p w (by omega : h-1<h)
  have e : twist u x-y ∈ I^(h-1+1) := r.1
  rw [Nat.sub_add_cancel d,q,Ideal.mem_bot] at e
  rw [sub_eq_zero] at e
  exact ⟨u,a,by rw [e];exact c.mono (Nat.mul_le_mul_right _ (Nat.sub_le ..))⟩

end WilliamsSSE.Paper.Corner
end
