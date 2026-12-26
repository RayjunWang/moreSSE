import Paper.LocalBinaryTime

/-! # A Boolean decision on binary strings with a polynomial local time bound -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Machine.Bit Machine.Bit.Tapes
open ShortLag (digits)
variable {U : Type} {n f g : U → ℕ}

/-- The bound is measured on the actual input stream. The input family can
be a subtype, as in the vanishing test on valid signed words. -/
def BitTest (f : U → ℕ) (H : U → Prop) : Prop :=
  ∃ (R : Type) (_ : Fintype R) (k : ℕ) (D : Program R k) (P : Polynomial ℕ),
    ∀ x, let input := stream (f x)
         ∃ t, t ≤ P.eval input.length ∧ ∃ a,
           Path D (P.eval input.length+1) t (D.start input) a ∧
             D.step a = none ∧ (D.answer a.state = true ↔ H x)

theorem path_larger {R : Type} {k m l t : ℕ} {D : Program R k}
    {a b : Frame R k} (p : Path D m t a b) (h : m ≤ l) : Path D l t a b := by
  induction p with
  | nil w => exact .nil (fun i => (w i).trans_le h)
  | cons w e _ ih => exact .cons (fun i => (w i).trans_le h) e ih

theorem BitTime.test {H : U → Prop}
    (w : BitTime f (fun x => Fast.bit (H x))) : BitTest f H := by
  obtain ⟨R,t,k,D,P,v⟩ := w
  refine ⟨R,t,k,D,P+P+1+1,fun x => ?_⟩
  obtain ⟨s,b,a,r,h,_,_,e⟩ := v x
  dsimp only at b ⊢
  simp only [Polynomial.eval_add,Polynomial.eval_one]
  exact ⟨2*(s+1),by omega,a,path_larger r (by omega),h,
    e.trans (by by_cases q : H x <;> simp [Fast.bit,q])⟩

theorem orbit_local : BitTest orbitCode reachesCone :=
  orbit_machine.on_bits.test

end WilliamsSSE.Paper.Fast
end
