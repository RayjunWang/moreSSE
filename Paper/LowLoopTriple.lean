import Paper.LowLoopPair

/-! # Expanding sums over based walks of length three -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
variable {X : Type} [AddCommMonoid X]

abbrev Trio (P : Mat m n) (Q : Mat n m) :=
  Σ z : Fin m × Fin m × Fin m × Fin n × Fin n × Fin n,
    Letters P Q z.1 z.2.1 z.2.2.2.1 × Letters P Q z.2.1 z.2.2.1 z.2.2.2.2.1 ×
    Letters P Q z.2.2.1 z.1 z.2.2.2.2.2

def three (z : Trio P Q) : Track 3 P Q :=
  ![arc P Q z.1.1 z.1.2.1 z.1.2.2.2.1 z.2.1,
    arc P Q z.1.2.1 z.1.2.2.1 z.1.2.2.2.2.1 z.2.2.1,
    arc P Q z.1.2.2.1 z.1.1 z.1.2.2.2.2.2 z.2.2.2]

theorem sum_three (w : Track 3 P Q → X) (h : ∀ x, ¬Closed x → w x=0) :
    (∑ x, w x) =
    ∑ i, ∑ j, ∑ u, ∑ k, ∑ l, ∑ t, ∑ a, ∑ b, ∑ c,
      w ![arc P Q i j k a,arc P Q j u l b,arc P Q u i t c] := by
  have cl (z : Trio P Q) : Closed (three z) := by intro i;fin_cases i <;> rfl
  let g (x : Track 3 P Q) (p : Closed x) : Trio P Q :=
    ⟨((x 0).src,(x 1).src,(x 2).src,(x 0).mid,(x 1).mid,(x 2).mid),
      pack (x 0) (p 0),pack (x 1) (p 1),pack (x 2) (p 2)⟩
  have r (x : Track 3 P Q) (p : Closed x) : three (g x p) = x := by
    funext i
    fin_cases i
    · exact repack (x:=x 0) (p 0)
    · exact repack (x:=x 1) (p 1)
    exact repack (x:=x 2) (p 2)
  rw [closed_sum (P:=P) (Q:=Q) (T:=Trio P Q) three cl g (fun _ => rfl) r w h]
  rw [Fintype.sum_sigma]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro i _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro j _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro u _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro k _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro l _
  apply sum_congr rfl; intro t _
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl; intro a _
  rw [Fintype.sum_prod_type]
  rfl

end WilliamsSSE.Paper.LowPeriods
end
