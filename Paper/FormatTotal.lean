import Paper.FormatStack
import Paper.FormatControl

/-! # A total decision for the binary language of strongly equivalent pairs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Bit.Tapes.Language
open Polynomial
open Binary.Format (Positive)
open ShortLag (digits)
variable {Q : Type} {k n t s x : ℕ} {D : Program Q k} {p q : Frame Q k} {w : List Bool}

def Bounded (D : Program Q k) (P : Polynomial ℕ)
    (S : List Bool → Prop) (w : List Bool) : Prop :=
  let N := w.length
  let L := P.eval N
  ∃ t : ℕ, ∃ o, Path D (L+1) t (D.start w) o ∧
    D.step o = none ∧ (S w ↔ D.answer o.state = true) ∧
    t < 2^L ∧ t < 2^((N+2)^digits (N+2))

theorem reject_bound (D : Program Q k) (P : Polynomial ℕ) (h : w.head? ≠ some true) :
    Bounded (checked D) P Yes w := by
  have hn : ¬Yes w := fun e => h e.leading
  refine ⟨0,(checked D).start w,Path.nil (fun _ => Nat.zero_lt_succ _),
    reject D h,?_,by positivity,by positivity⟩
  change Yes w ↔ false = true
  simp [hn]

/-- One machine on all binary strings. It rejects noncanonical encodings. -/
theorem all_strings :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Program Q k) (P : Polynomial ℕ),
      ∀ w : List Bool, Bounded D P Yes w := by
  obtain ⟨R,u,k,M,P,r⟩ := numerical
  refine ⟨Option (Control R k),inferInstance,k,checked (compile M),P,fun w => ?_⟩
  by_cases h : w.head? = some true
  · obtain ⟨x,hx,rfl⟩ := from_bits h
    obtain ⟨t,v,b,f,e,c,d⟩ := r x
    obtain ⟨o,g,z,a⟩ := simulation b f
    have p := initial_path h (by positivity) g
    unfold Bounded
    dsimp only
    rw [stream_length hx] at p ⊢
    refine ⟨_,lifted o,p,?_,(yes_stream x).trans (e.trans a.symm),c,d⟩
    · rw [lifted_step,z]
      rfl
  · exact reject_bound _ _ h

end WilliamsSSE.Paper.Machine.Bit.Tapes.Language
end
