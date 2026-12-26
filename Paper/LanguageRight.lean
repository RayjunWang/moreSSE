import Paper.LanguageCount

/-! # Right rays and their finite prefixes -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Language
open Matrix Finset Filter
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j : I}
  {n : ℕ}

def prefixOf {α : Type} : ℕ → (ℕ → α) → List α
  | 0, _ => []
  | n+1, w => w 0 :: prefixOf n (fun i => w (i+1))

theorem prefix_eq {α : Type} (n : ℕ) (w : ℕ → α) :
    prefixOf n w = List.ofFn (fun i : Fin n => w i.val) := by
  induction n generalizing w with
  | zero => simp [prefixOf]
  | succ n ih => rw [prefixOf,List.ofFn_succ,ih]; rfl

def Ray (w : ℕ → Letter A) : Prop := ∀ n, (w n).2.1 = (w (n+1)).1

theorem Ray.mem {w : ℕ → Letter A} (p : Ray w) (n : ℕ) :
    prefixOf n w ∈ atVertex A n (w 0).1 := by
  induction n generalizing w with
  | zero => simp [prefixOf,atVertex]
  | succ n ih =>
    apply atVertex_succ.mpr
    refine ⟨(w 0).2,_,?_,rfl⟩
    rw [p 0]
    exact ih (w:=fun j => w (j+1)) (fun j => p (j+1))

def prepend (e : Letter A) (w : ℕ → Letter A) : ℕ → Letter A
  | 0 => e
  | k+1 => w k

omit [Fintype I] [DecidableEq I] in
theorem Ray.prepend {w : ℕ → Letter A} (p : Ray w) (e : Letter A)
    (a : e.2.1 = (w 0).1) : Ray (Language.prepend e w) := by
  intro n
  cases n with
  | zero => exact a
  | succ n => exact p n

end WilliamsSSE.Paper.Words.Language
end
