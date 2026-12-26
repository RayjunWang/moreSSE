import SSE

/-! # Quiet projections on a remote interval of delay levels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Delay WilliamsSSE.Calm WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {H d N : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
variable {E F : Block I} {p : ℤ → Block I} {x y z : ℤ}

structure Projection (F : Block I) where
  tag : I → Bool
  square : F*F=F
  support : ∀ i j, F i j ≠ 0 → (i=j ∧ F i j=1) ∨ (tag i=false ∧ tag j=true)

def grade (π : Projection F) (N : ℕ) (y : ℤ) (a : Site H I) : ℤ :=
  height a + if height a ≤ y ∧ π.tag a.2=true then N+1 else 0

omit [DecidableEq I] in
theorem roof (π : Projection F) (a : Site H I) :
    grade π N y a ≤ height a+N+1 := by unfold grade;split <;> omega

omit [DecidableEq I] in
theorem floor (π : Projection F) (a : Site H I) :
    height a ≤ grade π N y a := by unfold grade;split <;> omega

theorem walk_line (π : Projection F) (v : ∀ s, 0<s → p s=0)
    (b : ∀ s, s≤y → p s=0) : Walk (grade π N y) (line H p) := by
  intro a l t
  have w := (bounded H v).walk a l t
  by_cases e : height a ≤ y ∧ π.tag a.2=true
  · obtain ⟨c,u⟩ := follows (.inr (b _ e.1)) t
    have j : height l ≤ y ∧ π.tag l.2=true := ⟨by omega,u ▸ e.2⟩
    rw [grade,grade,if_pos e,if_pos j]
    omega
  rw [grade,if_neg e]
  have := floor (N:=N) (y:=y) π l
  omega

theorem walk_changed (π : Projection F) (v : ∀ s, 0<s → p s=0)
    (b : ∀ s, s≤y → p s=0) (u : x+N≤y) (E : Block I) :
    Walk (grade π N y) (changed H p x y E) := by
  intro a l t
  rw [change] at t
  split at t
  next e =>
    have r := roof (N:=N) (y:=y) π a
    have s := floor (N:=N) (y:=y) π l
    omega
  rw [add_zero] at t
  exact walk_line π v b a l t


end WilliamsSSE.Paper.Collar
end
