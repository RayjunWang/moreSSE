import Paper.TimeWitnessPoly

/-! # A simultaneous polynomial bound for the delay and the lag -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Witness
open Williams.PositiveDelay Matrix
open ShortLag (digits)
open Machine.Binary
variable {m n k l a b t r d : ℕ}

theorem lag_at (x : Triple) (e : tripleSize x ≤ r) :
    lagged x ↔ ∃ a k, 0 < k ∧ PosLag.At x.1.2 x.2.1.2 x.2.2 a k ∧
      digits a + digits k ≤ budget r := by
  obtain ⟨c,d,f,g,h⟩ := sizes x e
  constructor
  · intro v
    obtain ⟨a,u,k,w,p,t⟩ := (PosLag.bounded f g h).mp v
    exact ⟨a,k,p,t,(Nat.add_le_add (width_of u) (width_of w)).trans (dominated c d)⟩
  · rintro ⟨a,k,u,p,_⟩
    exact ⟨a,k,u,p⟩

theorem delay_lag :
    ∃ P : Polynomial ℕ, ∀ x : Triple, ∀ r ≥ tripleSize x, lagged x ↔
      ∃ a k, 0 < k ∧ PosLag.At x.1.2 x.2.1.2 x.2.2 a k ∧
        digits a + digits k ≤ P.eval r := by
  obtain ⟨P,b⟩ := cost
  refine ⟨P,fun x r e => ?_⟩
  constructor
  · intro v
    obtain ⟨a,k,q,u,d⟩ := (lag_at x e).mp v
    exact ⟨a,k,q,u,d.trans (b r)⟩
  · rintro ⟨a,k,q,u,_⟩
    exact ⟨a,k,q,u⟩

end WilliamsSSE.Paper.Fast.Witness
end
