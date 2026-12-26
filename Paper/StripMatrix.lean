import Paper.TrimCut
import Paper.MassBound

/-! # Level inclusions and selected submatrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
abbrev Rect (I J : Type) := Matrix I J ℕ
variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

def inc (e : J → I) : Rect J I := of fun i j => if e i = j then 1 else 0

omit [Fintype J] [Fintype K] in
theorem inc_mul (e : J → I) (X : Rect I K) :
    inc e * X = X.submatrix e id := by
  ext i j
  simp [inc,Matrix.mul_apply,ite_mul]

omit [Fintype J] [Fintype K] in
theorem mul_inc (e : J → I) (X : Rect K I) :
    X * (inc e)ᵀ = X.submatrix id e := by
  ext i j
  simp [inc,Matrix.mul_apply,mul_ite]

omit [Fintype J] [Fintype K] in
theorem select (e : J → I) (f : K → I) (X : Rect I I) :
    inc e * X * (inc f)ᵀ = X.submatrix e f := by
  rw [inc_mul,mul_inc]
  rfl

omit [Fintype J] in
theorem inc_unit [DecidableEq J] {e : J → I} (h : Function.Injective e) :
    inc e * (inc e)ᵀ = 1 := by
  rw [mul_inc]
  ext i j
  simp [inc,h.eq_iff,Matrix.one_apply]

def supported (e : J → I) (X : Rect J J) : Rect I I := (inc e)ᵀ * X * inc e

omit [Fintype I] in
theorem support_entry (e : J → I) (X : Rect J J) {i j : I}
    (h : 0 < supported e X i j) : (∃ a, e a = i) ∧ ∃ b, e b = j := by
  obtain ⟨b,g,u⟩ := pos_mul.mp h
  obtain ⟨a,v,_⟩ := pos_mul.mp g
  refine ⟨⟨a,?_⟩,⟨b,?_⟩⟩
  · by_contra z
    simp [inc,z] at v
  · by_contra z
    simp [inc,z] at u

theorem support_on {e : J → I} (X : Rect J J) (h : Function.Injective e) :
    inc e * supported e X = X * inc e := by
  rw [supported,← Matrix.mul_assoc,← Matrix.mul_assoc,inc_unit h,Matrix.one_mul]

omit [Fintype J] [Fintype K] in
theorem inc_disjoint {e : J → I} {f : K → I} (h : ∀ i j, e i ≠ f j) :
    inc e * (inc f)ᵀ = 0 := by
  rw [mul_inc]
  ext i j
  simp [inc,h]

structure AtLevel (u : I → ℕ) (k : ℕ) (e : J → I) : Prop where
  inj : Function.Injective e
  here : ∀ i, u (e i) = k
  onto : ∀ x, u x = k → ∃ i, e i = x

variable {u : I → ℕ} {e : J → I} {f : K → I}
omit [Fintype J] [Fintype K] in
theorem AtLevel.disjoint (p : AtLevel u a e) (q : AtLevel u b f) (h : a ≠ b) :
    inc e * (inc f)ᵀ = 0 := by
  apply inc_disjoint
  intro i j z
  exact h ((p.here i).symm.trans ((congrArg u z).trans (q.here j)))

omit [Fintype I] [Fintype J] in
theorem AtLevel.cut (h : AtLevel u a e) :
    Cut (fun i => u i = a) (fun _ => True) e :=
  ⟨h.inj,fun j => ⟨h.here j,trivial⟩,fun i p _ => h.onto i p⟩

theorem at_level (u : I → ℕ) (a : ℕ) : ∃ n, ∃ e : Fin n → I, AtLevel u a e := by
  obtain ⟨n,e,h⟩ := make_cut (fun i => u i = a) (fun _ => True)
  exact ⟨n,e,h.inj,fun i => (h.keep i).1,fun i h' => h.onto i h' trivial⟩

omit [Fintype J] [Fintype L] in
theorem AtLevel.contract {g : L → I} (t : AtLevel u a f)
    (X Y : Rect I I) (p : ∀ i j k, 0 < X (e i) j → 0 < Y j (g k) → u j = a) :
    X.submatrix e f * Y.submatrix f g = (X*Y).submatrix e g := by
  ext i k
  exact drop_zero t.cut (fun j => X (e i) j) (fun j => Y j (g k))
    (fun j x y => ⟨p i j k x y,trivial⟩)

end WilliamsSSE.Paper.Strip
end
