import Paper.ExplicitLarge
import Paper.ExplicitShort

/-! # One machine with both polynomial space and an absolute time limit -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Explicit
open Polynomial
open ShortLag (digits)
variable {R : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

theorem timing (w : Track M (2^P.eval (digits x)-1) t (M.start x) v)
    (e : M.step v = none) (h : t < 2^P.eval (digits x)) :
    let L := (polynomial P).eval (digits x)
    ∃ j o, Track (prepare M P) (2^L-1) j ((prepare M P).start x) o ∧
      (prepare M P).step o = none ∧ (v.2 0 = 0 ↔ o.2 0 = 0) ∧
      j < 2^(min L (exponent (digits x))) := by
  have g := storage P (digits x)
  have b := w.mono g.1
  obtain ⟨n,c,y,p,a⟩ := stopped (threshold P) x
  rcases a with rfl|⟨u,rfl⟩
  · obtain ⟨d,r⟩ := started (a:=2^P.eval (threshold P)) p b e
    exact ⟨_,_,d,r,Iff.rfl,full_budget p.size h⟩
  have o := p.done.trans u
  have f := h.le.trans (Nat.pow_le_pow_right (by decide) (growing P o))
  obtain ⟨z,i,k',a'⟩ := cached p u (b.left 0) g.2 w e f
  exact ⟨_,_,i,k',a',scan_budget p.size⟩

open Binary (code)

theorem sse :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Device Q k) (P : Polynomial ℕ),
    ∀ A B : WilliamsSSE.Square,
      let input := code (A,B)
      let N := digits input
      let L := P.eval N
      ∃ t : ℕ, ∃ o : Point Q k, Track D (2^L-1) t (D.start input) o ∧
        D.step o=none ∧ (WilliamsSSE.SSE A B ↔ o.2 0=0) ∧
          t < 2^L ∧ t < 2^((N+2)^digits (N+2)) := by
  obtain ⟨R,q,k,M,P,w⟩ := sse_machine
  refine ⟨State R (threshold P),inferInstance,k,prepare M P,polynomial P,fun A B => ?_⟩
  obtain ⟨t,v,b,h,e,u⟩ := w A B
  obtain ⟨j,o,p,z,r,m⟩ := timing b h u
  exact ⟨j,o,p,z,e.trans r,m.trans_le (Nat.pow_le_pow_right (by decide) (min_le_left ..)),
    m.trans_le (Nat.pow_le_pow_right (by decide) (min_le_right ..))⟩

end WilliamsSSE.Paper.Machine.Bit.Explicit
end
