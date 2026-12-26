import Paper.BinaryCheckerExact

/-!
# Checking a supplied word against a binary input
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Machine.Bit.BinaryChecker
open BoundedRun Tapes
open ShortLag (digits)

def check (w : List Bool) (v : WilliamsSSE.Word) : Bool :=
  match parse w with
  | none => false
  | some p => Checks.accepts p v

theorem check_code (A B : WilliamsSSE.Square) (v : WilliamsSSE.Word) :
    check (stream (Binary.code (A,B))) v = true ↔ ValidWord A B v := by
  simp only [check,parse_code,Checks.accepts_iff,records,decode_record]

theorem check_iff (w : List Bool) (v : WilliamsSSE.Word) :
    check w v = true ↔ ∃ A B : WilliamsSSE.Square,
      stream (Binary.code (A,B)) = w ∧ ValidWord A B v := by
  constructor
  · intro h
    unfold check at h
    cases e : parse w with
    | none => rw [e] at h; contradiction
    | some p =>
      rw [e] at h
      exact ⟨_,_,image e,(Checks.accepts_iff p v).mp h⟩
  rintro ⟨A,B,rfl,h⟩
  exact (check_code A B v).mpr h

theorem exists_iff (w : List Bool) :
    (∃ v, check w v = true) ↔ accept w = true := by
  rw [accept_iff]
  constructor
  · rintro ⟨v,h⟩
    obtain ⟨A,B,e,g⟩ := (check_iff w v).mp h
    exact ⟨A,B,e,(Checks.valid_iff_sse _ _).mp ⟨v,g⟩⟩
  rintro ⟨A,B,rfl,h⟩
  obtain ⟨v,g⟩ := (Checks.valid_iff_sse _ _).mpr h
  exact ⟨v,(check_code _ _ _).mpr g⟩

theorem conjugacy (w : List Bool) :
    (∃ v, check w v = true) ↔ Language.Dynamical w :=
  (exists_iff w).trans ((accept_iff w).trans (Language.dynamical_iff w).symm)

end WilliamsSSE.Paper.Machine.Bit.BinaryChecker
