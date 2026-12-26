import Paper.RowSum

/-! # A merge of integer rows with cancellation at equal indices -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}
variable {R S : Rows} {r s : Row}

def blend (i : ℕ) (a : ℤ) (tail : Row → Row) : Row → Row
  | [] => (i,a)::tail []
  | (j,b)::s =>
    if i < j then (i,a)::tail ((j,b)::s)
    else if j < i then (j,b)::blend i a tail s
    else if a+b=0 then tail s else (i,a+b)::tail s

def combine : Row → Row → Row
  | [] => id
  | (i,a)::r => blend i a (combine r)

theorem blend_coeff (i : ℕ) (a : ℤ) (tail : Row → Row) (x : ℤ)
    (h : ∀ s, coeff (tail s) k = x+coeff s k) (s : Row) :
    coeff (blend i a tail s) k = (if i=k then a else 0)+x+coeff s k := by
  induction s with
  | nil => simp [blend,coeff,h]
  | cons p s ih =>
    rcases p with ⟨j,b⟩
    rw [blend]
    split
    · rw [coeff,h,add_assoc]
    split
    · rw [coeff,ih,coeff];abel
    have e : j=i := by omega
    subst j
    split <;> simp only [coeff,h] <;> split <;> omega

theorem combine_coeff (r s : Row) (k : ℕ) :
    coeff (combine r s) k = coeff r k + coeff s k := by
  induction r generalizing s with
  | nil => simp [combine,coeff]
  | cons p r ih =>
    rcases p with ⟨i,a⟩
    rw [combine,blend_coeff _ _ _ _ ih,coeff]

def scaled (a : ℤ) (r : Row) := r.map fun p => (p.1,a*p.2)

theorem scaled_coeff (a : ℤ) (r : Row) (k : ℕ) :
    coeff (scaled a r) k = a*coeff r k := by
  induction r with
  | nil => simp [scaled,coeff]
  | cons p r ih =>
    rcases p with ⟨i,b⟩
    simp only [scaled,List.map_cons,coeff,mul_add,mul_ite,mul_zero]
    rw [← scaled,ih]

def applyRows (S : Rows) : Row → Row
  | [] => []
  | (i,a)::r => combine (scaled a (atRow S i)) (applyRows S r)

theorem apply_coeff (S : Rows) (r : Row) (k : ℕ) :
    coeff (applyRows S r) k = act r (fun i => coeff (atRow S i) k) := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨i,a⟩
    rw [applyRows,combine_coeff,scaled_coeff,ih]
    rfl

end WilliamsSSE.Paper.RowTest
end
