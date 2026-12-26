import Paper.BinaryCheckerProof

/-!
# Primitive recursion and agreement with deterministic decision
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Machine.Bit.BinaryChecker
open BoundedRun Tapes
open ShortLag (digits)

open Primrec
open scoped Classical

theorem check_primitive : Primrec₂ check := by
  have h : Primrec fun x : List Bool × WilliamsSSE.Word =>
      if Canonical x.1 then Checks.accepts (readPair x.1) x.2 else false :=
    Primrec.ite (canonical_primitive.comp fst) (Checks.accepts_prim.comp
      (read_primitive.comp fst) snd) (Primrec.const false)
  refine h.of_eq ?_
  rintro ⟨w,v⟩
  change (if Canonical w then _ else _) = check w v
  rw [check,parse_eq,unpack]
  split <;> rfl

theorem verified_language :
    ∃ (Q : Type) (_ : Fintype Q) (k : ℕ) (D : Program Q k) (P : Polynomial ℕ),
      ∀ w : List Bool,
        let N := w.length
        let L := P.eval N
        ∃ t : ℕ, ∃ o, Path D (L+1) t (D.start w) o ∧
          D.step o = none ∧
          (D.answer o.state = true ↔ ∃ v, check w v = true) ∧
          (D.answer o.state = true ↔ Language.Dynamical w) ∧
          (parse w = none → D.answer o.state = false) ∧
          t < 2^L ∧ t < 2^((N+2)^digits (N+2)) := by
  obtain ⟨Q,u,k,D,P,h⟩ := agreement
  refine ⟨Q,u,k,D,P,fun w => ?_⟩
  obtain ⟨t,o,p,z,g,a,_,r,b,c⟩ := h w
  exact ⟨t,o,p,z,(g ▸ (exists_iff w).symm : D.answer o.state = true ↔ _),a,
    fun e => r ((parse_eq w).symm.trans e),b,c⟩

end WilliamsSSE.Paper.Machine.Bit.BinaryChecker
