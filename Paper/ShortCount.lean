import Paper.ShortPaths

/-!
# Counting least-period points of the given two-sided graph
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
open WilliamsSSE.Orbits
variable {m n r N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

def HasLongPeriods (A : Mat m m) (N : ℕ) : Prop :=
  ∀ d : ℕ, N < d → ∃ x : (edgeGraph A).X, LeastPeriod x d

theorem actual_count (A : Mat m m) (d : ℕ) [NeZero d] :
    Nat.card {x : (edgeGraph A).X // LeastPeriod x d} = count d A :=
  (Nat.card_congr (exactEquiv A d)).symm

theorem occurs (A : Mat m m) (d : ℕ) [NeZero d] :
    0 < count d A ↔ ∃ x : (edgeGraph A).X, LeastPeriod x d := by
  rw [count,Nat.card_eq_fintype_card,Fintype.card_pos_iff]
  constructor
  · rintro ⟨x⟩
    exact ⟨_,(exactEquiv A d x).property⟩
  rintro ⟨x,h⟩
  exact ⟨(exactEquiv A d).symm ⟨x,h⟩⟩

theorem all_later (A : Mat m m) (N : ℕ) :
    HasLongPeriods A N ↔ SG.Tail A N := by
  constructor
  · exact fun h d _ e => (occurs A d).mpr (h d e)
  intro h d e
  let : NeZero d := ⟨by omega⟩
  exact (occurs A d).mp (h d e)

theorem short_card (N : ℕ) (A : Mat m m) :
    Nat.card (ShortPaths N A) = ∑ i : Fin N, count (i.val+1) A := by
  rw [← Nat.card_congr (assemblePhases N A),Nat.card_eq_fintype_card,Fintype.card_sigma]
  simp only [count,Nat.card_eq_fintype_card]

end WilliamsSSE.Paper.Conjugacy
end
