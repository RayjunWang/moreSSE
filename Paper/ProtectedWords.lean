import Paper.ProtectedLength

/-! # The actual edge words, including labels of parallel edges -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)
variable {F G : Finset (Seq m)} {N K e : ℕ}

abbrev Letter (A : Mat m m) := Σ i : Fin m, Σ j : Fin m, Fin (A i j)

/-- All admissible words of the indicated length. -/
abbrev Words (A : Mat m m) (n : ℕ) :=
  {u : Fin n → Letter A // ∀ i j : Fin n, i.val+1 = j.val → (u i).2.1 = (u j).1}

def block (n : ℕ) (x : Seq m) (h : OK A x) : Words A n :=
  ⟨fun i => ⟨(x i.val).1,(x (i.val+1)).1,⟨(x i.val).2,h _⟩⟩,
    fun _ _ t => congrArg (fun k => (x k).1) t⟩

def adjacent (u v : Words A (w+1)) := ∀ i : Fin w, u.val i.succ = v.val i.castSucc

def letter (e : Letter A) : Fin m × ℕ := (e.1,e.2.2.val)

theorem block_read (a : OK A x) (b : OK A y) (e : block n x a = block n y b) :
    Same n x y := by
  intro i l
  exact congrArg (fun u : Words A n => letter (u.val ⟨i,l⟩)) e

theorem follows (a : OK A x) (b : OK A y) (e : adjacent (w:=w) (block _ x a) (block _ y b)) :
    Same w (shift x) y := by
  intro i l
  exact congrArg letter (e ⟨i,l⟩)

theorem moves (a : OK A x) (b : OK A (shift x)) :
    adjacent (w:=w) (block _ x a) (block _ (shift x) b) := fun _ => rfl

theorem bounded (A : Mat m m) (n : ℕ) :
    Fintype.card (Words A n) ≤ ceiling A ^ n := by
  have h : Fintype.card (Letter A) = ceiling A := by simp [Letter,ceiling]
  refine (Fintype.card_le_of_injective (fun u : Words A n => u.val)
    Subtype.val_injective).trans ?_
  rw [Fintype.card_fun,h,Fintype.card_fin]

theorem polynomial (A : Mat m m) (h : n ≤ b*lg K) :
    Fintype.card (Words A n) ≤ (2*(K+1))^(ceiling A*b) := by
  have l : 2^lg K ≤ 2*(K+1) := by
    rw [lg,pow_succ']
    exact Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))
  calc
    _ ≤ ceiling A ^ n := bounded _ _
    _ ≤ (2^ceiling A)^n := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    _ ≤ (2^ceiling A)^(b*lg K) := Nat.pow_le_pow_right (by positivity) h
    _ = (2^lg K)^(ceiling A*b) := by rw [← pow_mul,← pow_mul]; ring
    _ ≤ _ := Nat.pow_le_pow_left l _

end WilliamsSSE.Paper.Protected
end
