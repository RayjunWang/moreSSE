import Paper.JointPhase

/-! # The canonical cyclic presentation and its coordinate sections -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Joint
open Williams Williams.Components Williams.Action Matrix

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {g : I → ℕ} {h : J → ℕ} {d : K → ℕ} {n m l k : ℕ}
  {A P : Matrix I I ℕ} {B Q : Matrix J J ℕ} {C : Matrix K K ℕ}
  {H U : Matrix I J ℕ} {V Y : Matrix J I ℕ}
  {R : Matrix J K ℕ} {S : Matrix K J ℕ}
open Actions
variable {E F : Type}

variable {p : ℕ}


namespace Cycle

variable [NeZero p]

def level (p : ℕ) (x : Fin p × I) := x.1.val

def next (i : Fin p) : Fin p := ⟨(i.val+1)%p,Nat.mod_lt _ (NeZero.pos p)⟩

def put (i : Fin p) : Matrix I (Fin p × I) ℕ :=
  (1 : Matrix (Fin p × I) (Fin p × I) ℕ).submatrix (fun x => (i,x)) id

def link (i : Fin p) (A : Matrix I I ℕ) : Matrix I I ℕ := if i.val+1=p then A else 1

def spin (p : ℕ) [NeZero p] (A : Matrix I I ℕ) : Matrix (Fin p × I) (Fin p × I) ℕ :=
  Matrix.of fun x y => if y.1 = next x.1 then link x.1 A x.2 y.2 else 0

def copies (p : ℕ) (U : Matrix I J ℕ) : Matrix (Fin p × I) (Fin p × J) ℕ :=
  Matrix.of fun x y => if y.1 = x.1 then U x.2 y.2 else 0

omit [DecidableEq J] [Fintype J] [NeZero p] in
theorem projection (i : Fin p) (X : Matrix (Fin p × I) J ℕ) (x : I) (y : J) :
    (put (I:=I) i * X) x y = X (i,x) y := by
  change ((1 : Matrix (Fin p × I) (Fin p × I) ℕ) * X) (i,x) y = _
  rw [Matrix.one_mul]

omit [Fintype I] [DecidableEq I] [NeZero p] in
theorem include_pos (i : Fin p) (U : Matrix I J ℕ) (x : I) (j : Fin p) (y : J) :
    (U * put (I:=J) i) x (j,y) = if j = i then U x y else 0 := by
  by_cases e : j=i
  · subst j
    simp [put,Matrix.mul_apply,Matrix.one_apply]
  simp [put,Matrix.mul_apply,e,Ne.symm e]

omit [DecidableEq J] [Fintype J] [NeZero p] in
theorem all_rows {X Y : Matrix (Fin p × I) J ℕ} (h : ∀ i, put (I:=I) i * X = put (I:=I) i * Y) :
    X = Y := by
  ext ⟨i,x⟩ y
  rw [← projection i X,← projection i Y,h]

omit [NeZero p] in
theorem copies_at (i : Fin p) (U : Matrix I J ℕ) :
    put (I:=I) i * copies p U = U * put (I:=J) i := by
  ext x ⟨j,y⟩
  rw [projection,include_pos]
  rfl

theorem spin_at (i : Fin p) (A : Matrix I I ℕ) :
    put (I:=I) i * spin p A = link i A * put (I:=I) (next i) := by
  ext x ⟨j,y⟩
  rw [projection,include_pos]
  rfl

end Cycle

end WilliamsSSE.Paper.Joint
end
