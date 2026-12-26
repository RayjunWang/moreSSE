import Paper.HeadStart
import Paper.ExplicitRun

/-! # Decidability in polynomial space on a local tape machine -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes
open Polynomial
open ShortLag (digits)
open Explicit (oddBit)
variable {R Q : Type} {k n m i j s t T x y a b c d h z : ℕ} {P : Polynomial ℕ}
  {M : Device R k} {u v : Point R k}

open Binary (code)

theorem input_size (u : WilliamsSSE.Square × WilliamsSSE.Square) : (stream (code u)).length = digits (code u) := by
  have e := (Binary.bounds u).1
  exact stream_length (Nat.ne_of_gt ((by positivity : 0 < 2^Binary.size u).trans_le e))

theorem overhead (h : t < 2^b) (n : ℕ) : 2*(n+t+1) < 2^(b+n+2) := by
  have e := Explicit.pow_extra b (n+1)
  rw [show b+n+2=b+(n+1)+1 by omega,pow_succ]
  omega

/-- Fixed finite control. Each work tape has four symbols and starts blank.
The alphabet of the one-way input is binary with a right endmarker. -/
theorem sse :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Program Q k) (P : Polynomial ℕ),
    ∀ A B : WilliamsSSE.Square,
      let input := stream (code (A,B))
      let N := input.length
      let L := P.eval N
      ∃ t : ℕ, ∃ o, Path D (L+1) t (D.start input) o ∧
        D.step o = none ∧ (WilliamsSSE.SSE A B ↔ D.answer o.state = true) ∧
        t < 2^(L+N+2) ∧ t < 2*(N+2^((N+2)^digits (N+2))+1) := by
  obtain ⟨R,q,k,M,P,w⟩ := Explicit.sse
  refine ⟨Control R k,inferInstance,k,compile M,P,fun A B => ?_⟩
  obtain ⟨t,v,r,h,e,b,c⟩ := w A B
  obtain ⟨o,z,d,a⟩ := simulation r h
  dsimp only
  rw [input_size] at z ⊢
  exact ⟨_,o,z,d,e.trans a.symm,overhead b _,by omega⟩

end WilliamsSSE.Paper.Machine.Bit.Tapes
end
