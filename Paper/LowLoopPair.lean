import Paper.LowWalk

/-! # Expanding sums over based walks of length two -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
variable {X : Type} [AddCommMonoid X]

abbrev Couple (P : Mat m n) (Q : Mat n m) :=
  Σ z : Fin m × Fin m × Fin n × Fin n,
    Letters P Q z.1 z.2.1 z.2.2.1 × Letters P Q z.2.1 z.1 z.2.2.2

def two (z : Couple P Q) : Track 2 P Q :=
  ![arc P Q z.1.1 z.1.2.1 z.1.2.2.1 z.2.1,
    arc P Q z.1.2.1 z.1.1 z.1.2.2.2 z.2.2]

theorem sum_two (w : Track 2 P Q → X) (h : ∀ x, ¬Closed x → w x=0) :
    (∑ x, w x) =
    ∑ i, ∑ j, ∑ k, ∑ l, ∑ a, ∑ b, w ![arc P Q i j k a,arc P Q j i l b] := by
  have c (z : Couple P Q) : Closed (two z) := by intro i;fin_cases i <;> rfl
  let g (x : Track 2 P Q) (p : Closed x) : Couple P Q :=
    ⟨((x 0).src,(x 1).src,(x 0).mid,(x 1).mid),pack (x 0) (p 0),pack (x 1) (p 1)⟩
  have r (x : Track 2 P Q) (p : Closed x) : two (g x p) = x := by
    funext i
    fin_cases i
    · exact repack (x:=x 0) (p 0)
    exact repack (x:=x 1) (p 1)
  rw [closed_sum (P:=P) (Q:=Q) (T:=Couple P Q) two c g (fun _ => rfl) r w h]
  simp only [Fintype.sum_sigma,Fintype.sum_prod_type]
  rfl

end WilliamsSSE.Paper.LowPeriods
end
