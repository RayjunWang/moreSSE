import Paper.ResidueCopies

/-! # One lost factor suffices for the entire cyclic vector -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

def Multiple (q : ℕ) (v : SG.Vector N) := ∃ w, v = q • w

theorem Multiple.zero (p : ℕ) : Multiple p (0 : SG.Vector N) := ⟨0,(smul_zero p).symm⟩

theorem Multiple.add {v w : SG.Vector N} (f : Multiple q v) (g : Multiple q w) :
    Multiple q (v+w) := by
  obtain ⟨x,rfl⟩ := f
  obtain ⟨y,rfl⟩ := g
  exact ⟨x+y,(smul_add ..).symm⟩

theorem Multiple.neg {v : SG.Vector N} (f : Multiple q v) : Multiple q (-v) := by
  obtain ⟨x,rfl⟩ := f
  exact ⟨-x,(smul_neg ..).symm⟩

theorem Multiple.raise {v : SG.Vector N} (f : Multiple (p^s) v) :
    Multiple (p^(s+1)) (p • v) := by
  obtain ⟨x,rfl⟩ := f
  exact ⟨x,by rw [pow_succ',mul_smul]⟩

theorem divisible (g : Permitted h x y) (p s : ℕ) :
    Multiple (p^s) (digit h ((p:RingAt N)^(s+1)*x) y) := by
  induction s generalizing x with
  | zero => exact ⟨_,by rw [pow_zero,one_smul]⟩
  | succ s ih =>
    suffices ∀ k x, Permitted h x y → (x*y)^(k+1)=0 →
        Multiple (p^(s+1)) (digit h ((p:RingAt N)^(s+2)*x) y) from
      this N x g (by rw [pow_succ,g.nil,zero_mul])
    intro k
    induction k with
    | zero =>
      intro z t e
      rw [zero_add,pow_one] at e
      obtain ⟨u,w⟩ := correct t p s
      rw [w,show u*z^2*y=u*z*(z*y) by ring,e,mul_zero,mul_zero,digit_zero,add_zero]
      exact (ih t).raise
    | succ k inner =>
      intro z t e
      obtain ⟨u,w⟩ := correct t p s
      rw [w]
      have v : Permitted h (u*z^2*y) y := by
        rw [show u*z^2*y=(u*z*y)*z by ring]
        exact t.mul _
      exact (ih t).raise.add (inner _ v (smaller e u))

end WilliamsSSE.Paper.Residues
end
