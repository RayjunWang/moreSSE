import Paper.RowProduct

/-! # Pivot rows and full row rank over the fraction field -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {P : Rect m n} {Q : Rect n k}

/-- The transpose is reduced row echelon form without zero rows. -/
def Echelon (P : Rect m n) : Prop :=
  ∃ f : Fin n → Fin m, StrictMono f ∧
    (∀ i j, P (f i) j = if i=j then 1 else 0) ∧ ∀ i j, i < f j → P i j = 0

/-- Full row rank, witnessed by clearing the denominator of a right inverse. -/
def OntoQ (P : Rect m n) : Prop :=
  ∃ (d : ℤ) (_ : 0 < d) (R : Rect n m), P * R = d • (1 : Rect m m)

theorem echelon_one : Echelon (1 : Rect m m) :=
  ⟨id,strictMono_id,fun _ _ => Matrix.one_apply,fun _ _ h =>
    Matrix.one_apply_ne (ne_of_lt h)⟩

theorem Echelon.mul (p : Echelon P) (q : Echelon Q) : Echelon (P * Q) := by
  obtain ⟨f,a,b,c⟩ := p
  obtain ⟨g,d,e,h⟩ := q
  refine ⟨f ∘ g,a.comp d,?_,?_⟩
  · intro i j
    simp only [Function.comp_apply,Matrix.mul_apply,b,ite_mul,one_mul,zero_mul,sum_ite_eq,
      mem_univ,if_true,e]
  · intro i j hij
    rw [Matrix.mul_apply]
    refine sum_eq_zero fun t _ => ?_
    rcases lt_or_ge t (g j) with u|u
    · rw [h t j u,mul_zero]
    · rw [c i t (hij.trans_le (a.monotone u)),zero_mul]

theorem onto_one : OntoQ (1 : Rect m m) := ⟨1,one_pos,1,by simp⟩

theorem OntoQ.mul (p : OntoQ P) (q : OntoQ Q) : OntoQ (P * Q) := by
  obtain ⟨a,ha,U,u⟩ := p
  obtain ⟨b,hb,V,v⟩ := q
  refine ⟨b*a,mul_pos hb ha,V*U,?_⟩
  rw [← Matrix.mul_assoc,Matrix.mul_assoc P Q,v,Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,u,mul_smul]

def Regular (P : Rect m n) (Q : Rect n m) := Echelon P ∧ OntoQ Q

end WilliamsSSE.Paper.RowTest
end
