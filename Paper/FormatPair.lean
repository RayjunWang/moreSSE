import Paper.FormatMatrix

/-! # A precise test for the image of the encoding of matrix pairs -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine.Binary.Format
open Polynomial
open ShortLag (digits)
variable {m n x y z : ℕ}

def pair (y : ℕ) : Instances := (parsed (tail y),parsed (rest (tail y)))

def Valid (y : ℕ) : Prop :=
  FieldOK y ∧ MatrixOK (tail y) ∧ MatrixOK (rest (tail y)) ∧
    rest (rest (tail y)) = 1 ∧ head y = size (pair y)

theorem pair_code (u : Instances) : pair (code u) = u := by
  rw [pair,code,tail_push,(parsed_written _ _).1,(parsed_written _ _).2,
    (parsed_written _ _).1]

theorem valid_code (u : Instances) : Valid (code u) := by
  rw [Valid,pair_code,code,head_push,tail_push,(parsed_written _ _).2,
    (parsed_written _ _).2]
  exact ⟨pushed _ _,matrix_written _ _,matrix_written _ _,rfl,rfl⟩

theorem Valid.rebuild (p : Valid y) : code (pair y) = y := by
  obtain ⟨e,a,b,t,v⟩ := p
  have f := b.rebuild
  rw [t] at f
  rw [code,← v]
  change push (head y) (write (parsed (tail y)) (write (parsed (rest (tail y))) 1)) = _
  rw [f,a.rebuild]
  exact e

theorem format_iff (y : ℕ) : Valid y ↔ ∃ u, code u = y :=
  ⟨fun p => ⟨_,p.rebuild⟩,by rintro ⟨u,rfl⟩; exact valid_code _⟩

def Positive (y : ℕ) : Prop := ∃ A B : WilliamsSSE.Square, code (A,B) = y ∧ WilliamsSSE.SSE A B

theorem positive_iff (y : ℕ) :
    Positive y ↔ Valid y ∧ WilliamsSSE.SSE (pair y).1 (pair y).2 := by
  constructor
  · rintro ⟨A,B,rfl,h⟩
    rw [pair_code]
    exact ⟨valid_code _,h⟩
  · rintro ⟨p,h⟩
    exact ⟨_,_,p.rebuild,h⟩

end WilliamsSSE.Paper.Machine.Binary.Format
end
