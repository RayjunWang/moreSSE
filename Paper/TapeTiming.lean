import Paper.TapeNumeric

/-! # The same numerical bound holds after the local simulation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j t T x y : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem tape_timing (w : Track M (2^P.eval (digits x)-1) t (M.start x) v)
    (e : M.step v = none) (h : t < 2^P.eval (digits x)) :
    let L := (polynomial P).eval (digits x)
    ∃ j o, Track (prepare M P) (2^L-1) j ((prepare M P).start x) o ∧
      (prepare M P).step o = none ∧ (v.2 0 = 0 ↔ o.2 0 = 0) ∧
      2*(digits x+j+1) < 2^(min L (exponent (digits x))) := by
  have g := storage P (digits x)
  have b := w.mono g.1
  obtain ⟨n,c,y,p,a⟩ := stopped (threshold P) x
  rcases a with rfl|⟨u,rfl⟩
  · obtain ⟨d,r⟩ := started (a:=2^P.eval (threshold P)) p b e
    exact ⟨_,_,d,r,Iff.rfl,long_tape p.size h⟩
  have o := p.done.trans u
  have f := h.le.trans (Nat.pow_le_pow_right (by decide) (growing P o))
  obtain ⟨z,i,k',a'⟩ := cached p u (b.left 0) g.2 w e f
  exact ⟨_,_,i,k',a',short_tape P p.size⟩

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
