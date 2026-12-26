import Paper.LowNine

/-! # Sparse integer rows and their two summation rules -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.RowTest
open Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed Matrix Finset
open LowPeriods
variable {m n k l : ℕ}

abbrev Row := List (ℕ × ℤ)
abbrev Rows := List Row

def atRow (R : Rows) (i : ℕ) : Row := R.getD i []

def coeff : Row → ℕ → ℤ
  | [], _ => 0
  | (i,a) :: r, j => (if i=j then a else 0) + coeff r j

def matrix (m n : ℕ) (R : Rows) : Rect m n :=
  Matrix.of fun i j => coeff (atRow R i.val) j.val

def fits (n : ℕ) (r : Row) := r.all fun p => decide (p.1 < n)
def within (n : ℕ) (R : Rows) := R.all (fits n)

def unique : Row → Bool
  | [] => true
  | (i,_) :: r => r.all (fun p => !(i == p.1)) && unique r

def proper (R : Rows) := R.all unique

def tally : Row → (ℕ → ℤ → ℤ) → ℤ
  | [], _ => 0
  | (i,a) :: r, f => f i a + tally r f

def act (r : Row) (f : ℕ → ℤ) := tally r fun i a => a*f i

def scan : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => scan n f + f n

theorem scan_sum (n : ℕ) (f : ℕ → ℤ) :
    scan n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,Fin.sum_univ_castSucc,ih]
    rfl

variable {R : Rows} {r : Row}

theorem all_at {f : Row → Bool} (a : R.all f = true) (b : f [] = true)
    (i : ℕ) : f (atRow R i) = true := by
  by_cases h : i < R.length
  · rw [atRow,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h,Option.getD_some]
    exact List.all_eq_true.mp a _ (List.getElem_mem h)
  rw [atRow,List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega),Option.getD_none]
  exact b

theorem valid (a : within n R = true) (i : ℕ) : fits n (atRow R i) = true :=
  all_at a rfl i

theorem simple (a : proper R = true) (i : ℕ) : unique (atRow R i) = true :=
  all_at a rfl i

theorem outside (a : r.all (fun p => !(k == p.1)) = true) : coeff r k = 0 := by
  induction r with
  | nil => rfl
  | cons p r ih =>
    rcases p with ⟨i,x⟩
    simp only [List.all_cons,Bool.and_eq_true,Bool.not_eq_true',beq_eq_false_iff_ne] at a
    simp [coeff,a.1.symm,ih a.2]

theorem fits_cons {a : ℤ} : fits n ((k,a)::r) = true ↔ k < n ∧ fits n r = true := by
  simp [fits]

theorem act_eq (b : fits n r = true) (f : ℕ → ℤ) :
    act r f = ∑ i : Fin n, coeff r i.val * f i.val := by
  induction r with
  | nil => simp [act,tally,coeff]
  | cons p r ih =>
    rcases p with ⟨i,x⟩
    obtain ⟨lt,h⟩ := fits_cons.mp b
    let a : Fin n := ⟨i,lt⟩
    have e (j : Fin n) : i=j.val ↔ a=j := ⟨fun h => Fin.ext h,fun h => congrArg Fin.val h⟩
    change x*f i + act r f = _
    simp only [coeff,add_mul,sum_add_distrib,ite_mul,zero_mul,e,ih h]
    rw [Fintype.sum_ite_eq]

end WilliamsSSE.Paper.RowTest
end
