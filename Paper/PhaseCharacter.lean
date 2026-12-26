import Paper.QuotientClock

/-! # Real characters on a corner vanish on its nilpotent ideal -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PhaseColor
open WilliamsSSE.Order Corner
variable {E F P : Type} [Ring E] [Ring F] {Λ : Subring E} {Ω : Subring F}
  {e f x y z : E} {π : E →+* F} {h : ℕ} {μ : E → ℝ}

structure Character (e : E) (μ : E → ℝ) : Prop where
  unit : μ e=1
  sub : ∀ {x y}, Arrow e e x → Arrow e e y → μ (x-y)=μ x-μ y
  mul : ∀ {x y}, Arrow e e x → Arrow e e y → μ (x*y)=μ x*μ y

theorem difference (u : Arrow e e x) (v : Arrow e e y) : Arrow e e (x-y) :=
  ⟨by rw [mul_sub,u.src,v.src],by rw [sub_mul,u.dst,v.dst]⟩

theorem Character.nil (a : Character e μ) (u : Arrow e e x) (b : IsNilpotent x) : μ x=0 := by
  have l : μ 0=0 := by simpa using a.sub u u
  have k (n : ℕ) : Arrow e e (x^(n+1)) ∧ μ (x^(n+1))=μ x^(n+1) := by
    induction n with
    | zero => simp [u]
    | succ n ih =>
      rw [pow_succ x (n+1),pow_succ (μ x) (n+1)]
      exact ⟨ih.1.mul u,(a.mul ih.1 u).trans (by rw [ih.2])⟩
  obtain ⟨n,r⟩ := b
  have j := (k n).2
  rw [pow_succ x,r,zero_mul,l] at j
  exact (show IsNilpotent (μ x) from ⟨n+1,j.symm⟩).eq_zero

theorem Character.same (a : Character e μ) (w : Corner.Reduction Λ Ω π z h)
    (u : Arrow e e x) (v : Arrow e e y) (p : π x=π y) : μ x=μ y := by
  have k := a.nil (difference u v) ⟨h,w.nil _ (by rw [map_sub,p,sub_self])⟩
  rwa [a.sub u v,sub_eq_zero] at k

theorem corner_copy (p : e*e=e) (x : E) : Arrow e e (e*x*e) :=
  ⟨by rw [← mul_assoc,← mul_assoc,p],by rw [mul_assoc,p]⟩

end WilliamsSSE.Paper.PhaseColor
end
