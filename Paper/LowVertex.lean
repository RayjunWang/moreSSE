import Paper.LowTieCount

/-! # The earliest rotation on a nonconstant vertex triple -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
open Williams.StationaryTriangles
variable {R R' : Rect m n} {S S' : Rect n m}
variable {i j u : Fin m} {k l t : Fin n}

abbrev Flat {X : Type} (a b c : X) := a=b ∧ b=c
abbrev Leads {X : Type} [LinearOrder X] (a b c : X) := a ≤ b ∧ a < c

theorem tag_cycle (h : ¬Flat i j u) (k l t : Fin n) (a b c x y z : ℕ) :
    (token i j k a x ≤ token j u l b y ∧ token i j k a x < token u i t c z) ↔
      Leads i j u := by
  simp only [token,Prod.Lex.toLex_lt_toLex,Prod.Lex.toLex_le_toLex]
  unfold Flat at h
  unfold Leads
  omega

theorem front_test (h : ¬Flat i j u)
    (a : Letters P Q i j k) (b : Letters P Q j u l) (c : Letters P Q u i t) :
    first3 (arc P Q i j k a) (arc P Q j u l b) (arc P Q u i t c) ↔ Leads i j u :=
  tag_cycle h k l t a.1 b.1 c.1 a.2 b.2 c.2

theorem back_test (h : ¬Flat k l t)
    (a : Letters P Q i j k) (b : Letters P Q j u l) (c : Letters P Q u i t) :
    next3 (arc P Q i j k a) (arc P Q j u l b) (arc P Q u i t c) ↔ Leads k l t :=
  tag_cycle h j u i a.2 b.2 c.2 b.1 c.1 a.1

theorem not_flat {X : Type} {a b c : X} (h : ¬Flat a b c) : ¬Flat b c a :=
  fun l => h ⟨(l.1.trans l.2).symm, l.1⟩

theorem both_vary (x : ¬Flat i j u) (y : ¬Flat k l t)
    (a : Letters P Q i j k) (b : Letters P Q j u l) (c : Letters P Q u i t) :
    move (arc P Q i j k a) (arc P Q j u l b) (arc P Q u i t c) =
      yes (Leads i j u) * (yes (Leads t k l) - yes (Leads l t k)) := by
  rw [move,front_test x,back_test (not_flat (not_flat y)),back_test (not_flat y)]
  rw [yes_and (Leads i j u),yes_and (Leads i j u),mul_sub]

end WilliamsSSE.Paper.LowPeriods
end
