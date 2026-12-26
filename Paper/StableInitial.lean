import Paper.StableReturn

/-! # Reading both directions after the stable projection -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
open WilliamsSSE.Filtered Williams.PositiveDelay
variable [Algebra ℚ E] {J : Type} [Fintype J] [DecidableEq J]
  {R : Subring (Matrix J J ℤ)} {T U X : R} {C : Matrix J J ℕ}
  {ι : E →ₐ[ℚ] Matrix J J ℚ} {i : R →+* E}

variable {V Y : R}

theorem Projection.first_read (p : Projection (i T) P n)
    (compat : ∀ x, ι (i x)=up x.val) (X : R) :
    Corner.Reads (watch ι P) T n (P*i X) (T^n*X) := by
  apply view_cleared compat
  · rw [← mul_assoc,p.fixed]
  rw [← mul_assoc,p.right,map_mul,map_pow]

theorem Projection.start (p : Projection (i T) P (n+1))
    (compat : ∀ x, ι (i x)=up x.val) (v : up T.val=Corner.timeOf C^q)
    (a : Cross T U V X Y k) :
    ∃ u : Corner.Pair (adjoin i.range p) (clock (i T) P) (P*i U) (P*i V),
      Corner.Reads (watch ι P) T (n+1) u.forward (T^(n+1)*X) ∧
      Corner.Reads (watch ι P) T (n+1+k) u.back (T^(n+1)*Y) := by
  have b := send_cross a i
  obtain ⟨u,l⟩ := p.initial (Λ:=i.range) b ⟨X,rfl⟩ ⟨Y,rfl⟩
  have j := time_reverse (p.pass b) p.clock_comm u l
  refine ⟨u,l.symm ▸ p.first_read compat X,?_⟩
  have h := p.first_read compat Y
  rw [← j,Corner.Reads,(p.timing compat v).power,← mul_assoc,← pow_add] at h
  exact h

end WilliamsSSE.Paper.StableOrder
end
