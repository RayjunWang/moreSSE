import Paper.FramePositive

/-! # Concatenation of bounded frame paths -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {m n r s t : ℕ} {X Y D : Fin s → Z r r} {u v : (Mat r)ˣ}

theorem Through.join (p : Through t m X Y u) (q : Through t n Y D v) :
    Through t (m+n) X D (u*v) := by
  induction p with
  | idle => simpa using q
  | @step _ _ _ _ _ k h p b _ ih =>
    rw [show k+1+n=k+n+1 by omega,mul_assoc]
    exact .step h p b (ih q)

theorem Through.edge (a : ∀ i, Small t (X i)) (b : ∀ i, Small t (Y i))
    (h : Acts X Y u) (p : Size t u) : Through t 1 X Y u := by
  simpa using Through.step a h p (Through.idle b)

theorem Through.size (p : Through t m X Y u) : Size ((r+t)*m) u := by
  induction p with
  | idle => simpa using id_size _
  | step _ _ b _ ih =>
    rw [Nat.mul_succ]
    exact (b.mul ih).mono (by omega)

end WilliamsSSE.Paper.Frames
end
