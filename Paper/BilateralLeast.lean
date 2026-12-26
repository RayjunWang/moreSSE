import Paper.BilateralPeriod

/-!
# Exact periods and the rotation of based edge paths
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n r d : ℕ} [NeZero d] {A : Mat m m} {B : Mat n n} {C : Mat r r}

def LeastPeriod {G : Graph} (x : G.X) (d : ℕ) : Prop :=
  0 < d ∧ shift x d = x ∧ ∀ n : ℕ, 0 < n → shift x n = x → d ≤ n

theorem full_iff_least (x : Point d A) :
    Periods.Full x.val ↔ LeastPeriod (periodicPath x) d := by
  rw [full_iff]
  constructor
  · intro h
    refine ⟨NeZero.pos d,periodic_fixed x,fun n hn e => ?_⟩
    rw [← periodic_turn,Int.cast_natCast] at e
    exact Nat.le_of_dvd hn (Fin.natCast_eq_zero.mp (h _ (periodic_inj e)))
  · rintro ⟨_,_,h⟩ i e
    by_contra hi
    have hn : 0 < i.val := Nat.pos_of_ne_zero (fun hz => hi (Fin.ext hz))
    exact (Nat.not_le_of_lt i.isLt) (h i.val hn (by
      rw [← periodic_turn,Int.cast_natCast,Fin.cast_val_eq_self,e]))

def exactEquiv (A : Mat m m) (d : ℕ) [NeZero d] :
    Exact d A ≃ {x : (edgeGraph A).X // LeastPeriod x d} where
  toFun x := ⟨periodicPath x.val,(full_iff_least _).mp x.property⟩
  invFun x := ⟨recover x.val x.property.2.1,(full_iff_least (recover x.val x.property.2.1)).mpr
    (by rw [recover_path x.val x.property.2.1]; exact x.property)⟩
  left_inv x := Subtype.ext (periodic_inj (recover_path (periodicPath x.val) (periodic_fixed x.val)))
  right_inv x := Subtype.ext (recover_path x.val x.property.2.1)

theorem exact_rotation (x : Exact d A) (k : ℤ) :
    (exactEquiv A d ((wheel d A).move x k)).val = shift (exactEquiv A d x).val k :=
  periodic_turn x.val k

end WilliamsSSE.Paper.Conjugacy
end
