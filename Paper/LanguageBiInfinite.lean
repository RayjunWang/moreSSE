import Paper.LanguageExtend

/-! # The two-sided edge shift and extension to negative times -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Language
open Matrix Finset Filter
variable {I : Type} {A : Matrix I I ℕ} {i j : I}
  {n : ℕ}

def Legal (w : ℤ → Letter A) : Prop := ∀ n, (w n).2.1 = (w (n+1)).1

def blocks (A : Matrix I I ℕ) (n : ℕ) : Set (List (Letter A)) :=
  {s | ∃ w : ℤ → Letter A, Legal w ∧ List.ofFn (fun i : Fin n => w i.val) = s}

def glue (v w : ℕ → Letter A) : ℤ → Letter A
  | .ofNat n => w n
  | .negSucc n => v n

theorem to_shift (p : Essential A) {w : ℕ → Letter A} (q : Ray w) :
    ∃ z : ℤ → Letter A, Legal z ∧ ∀ n : ℕ, z n = w n := by
  choose b h using (fun j => (p j).2)
  let v : ℕ → I := Nat.rec (motive:=fun _ => I) (w 0).1 (fun _ j => b j)
  let r : ℕ → Letter A := fun k => ⟨b (v k),v k,⟨0,Nat.pos_of_ne_zero (h (v k))⟩⟩
  refine ⟨glue r w,?_,fun _ => rfl⟩
  intro n
  cases n with
  | ofNat n => exact q n
  | negSucc n => cases n <;> rfl

theorem Legal.ray {w : ℤ → Letter A} (p : Legal w) : Ray (fun k => w k) := by
  intro k
  simpa only [Nat.cast_add,Nat.cast_one] using p k

end WilliamsSSE.Paper.Words.Language
end
