import Paper.Stairs

/-! # Exact divisions for every intermediate integer rectangle -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stairs
open Matrix Minors
variable {r i l : ℕ} {T U B R C D : M r}

/-- Integral division by a basis, after using the adjugate. -/
def divide (C D : M r) : M r :=
  Matrix.of fun i j => (C.adjugate * D) i j / C.det

theorem divide_mul (h : C.det ≠ 0) (D : M r) : divide C (C*D) = D := by
  ext i j
  rw [divide,Matrix.of_apply,← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul,
    Matrix.smul_apply,smul_eq_mul,Int.mul_ediv_cancel_left _ h]

theorem cancel (h : C.det ≠ 0) (e : C*U = C*B) : U=B := by
  have a := congrArg (divide C) e
  rwa [divide_mul h,divide_mul h] at a

theorem exactness (h : C.det ≠ 0) (w : ∀ i, generated C (D.col i)) :
    C * divide C D = D ∧ ∀ i j, C.det ∣ (C.adjugate * D) i j := by
  obtain ⟨v,rfl⟩ := (columns ..).mp w
  rw [divide_mul h,← Matrix.mul_assoc,adjugate_mul,Matrix.smul_mul,Matrix.one_mul]
  exact ⟨rfl,fun i j => ⟨v i j,rfl⟩⟩

theorem available (h : frame T U i C) (j : Fin r) : lattice T U i (C.col j) :=
  (h.2 _).mpr ⟨_,mulVec_single_one C j⟩

theorem coordinates (h : frame T U i C) (d : frame T U (i+1) D) :
    C * divide C D = D ∧ ∀ x y, C.det ∣ (C.adjugate * D) x y :=
  exactness h.1 (fun j => (h.2 _).mp (down (available d j)))

theorem transition (e : T*U = U*B) (h : frame T U i C) (d : frame T U (i+1) D) :
    D * divide D (T*C) = T*C ∧ ∀ x y, D.det ∣ (D.adjugate * (T*C)) x y :=
  exactness d.1 (fun j => (d.2 _).mp (up e (available h j)))

def action (T C : M r) := divide C (T*C)

theorem action_mul (e : T*U = U*B) (h : frame T U i C) : C * action T C = T*C :=
  (exactness h.1 (fun j => (h.2 _).mp
    (show lattice T U i ((T*C).col j) from invariant e (available h j)))).1

theorem factorization (e : T*U=U*B) (h : frame T U i C) (d : frame T U (i+1) D) :
    action T C = divide C D * divide D (T*C) ∧
    action T D = divide D (T*C) * divide C D := by
  constructor
  · apply cancel h.1
    rw [action_mul e h,← Matrix.mul_assoc,(coordinates h d).1,(transition e h d).1]
  · apply cancel d.1
    rw [action_mul e d,← Matrix.mul_assoc,(transition e h d).1,Matrix.mul_assoc,(coordinates h d).1]

def chain (v : ∀ i j, Recipe (enlarged T U i) (gcds (enlarged T U i)) j) (l i : ℕ) :=
  if i=0 then (1:M r) else if i=l then U else triangular (v i)

theorem staircases (u : T.det ≠ 0) (v : U*R=T^l) (p : 0 < l) :
    ∃ c : ∀ i j, Recipe (enlarged T U i) (gcds (enlarged T U i)) j,
      (∀ i j, (c i j).count ≤ Nat.clog 2 T.det.natAbs + 1) ∧
      chain c l 0 = 1 ∧ chain c l l = U ∧ ∀ i, frame T U i (chain c l i) := by
  choose a q w using intermediate u U
  refine ⟨a,q,by simp [chain],by simp [chain,p.ne'],?_⟩
  intro i
  rw [chain]
  split
  next e => subst i; exact initial _ _
  next =>
    split
    next e => subst i; exact final u v
    next => exact w _

end WilliamsSSE.Paper.Stairs
end
