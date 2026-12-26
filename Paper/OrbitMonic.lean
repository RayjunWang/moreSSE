import Paper.OrbitColumn

/-! # A monic recurrence exists with order at most the number of factors -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Finset
variable {l r : List ℂ} {a b : ℂ} {x y : Seq} {i j k n m d N R : ℕ}
  {A B C D K α : ℝ}

open Matrix
variable {c v u : Col k}

def coeffs : (l : List ℂ) → Col (l.length+1)
  | [] => fun _ => 1
  | a::l => expand a (coeffs l)

theorem leading (l : List ℂ) : coeffs l (Fin.last l.length) = 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    change expand a (coeffs l) (Fin.last (l.length+1)) = _
    rw [expand_top,ih]

theorem filter_eq (l : List ℂ) (x : Seq) : combo x (coeffs l) = apply l x := by
  induction l with
  | nil =>
    funext i
    change (∑ j : Fin 1, x (i+j.val)*1) = x i
    simp
  | cons a l ih =>
    rw [coeffs,expand_eq,ih,apply,front]

def Recurs (x : Seq) (c : Col k) := ∀ i, x (i+k) = combo x c i

def Order (x : Seq) (k : ℕ) := ∃ c : Col k, Recurs x c

theorem shorten {w : Col (k+1)}
    (p : ∀ i, combo x w i = 0) (t : w (Fin.last k) ≠ 0) : Order x k := by
  let v : Col k := fun j => w j.castSucc
  refine ⟨(-(w (Fin.last k))⁻¹) • v,?_⟩
  intro i
  rw [scale_col]
  have e := p i
  rw [combo,Fin.sum_univ_castSucc] at e
  change combo x v i + x (i+k)*w (Fin.last k) = 0 at e
  rw [eq_neg_of_add_eq_zero_left e,neg_mul_neg, mul_comm (x _),inv_mul_cancel_left₀ t]

theorem Kills.order (p : Kills l x) : Order x l.length := by
  apply shorten (w:=coeffs l)
  · rw [filter_eq]
    exact p
  · rw [leading]
    exact one_ne_zero

theorem smaller (p : ∀ i, combo x v i = 0) (t : v ≠ 0) : ∃ j < k, Order x j := by
  induction k with
  | zero => exact (t (Subsingleton.elim _ _)).elim
  | succ k ih =>
    by_cases e : v (Fin.last k) = 0
    · let w : Col k := fun j => v j.castSucc
      have z : v = extend w 0 := by
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [extend,Fin.snoc_last,e]
        · rw [extend,Fin.snoc_castSucc]
      have nz : w ≠ 0 := by
        intro a
        apply t
        rw [z,a]
        funext j
        refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [extend]
      rw [z] at p
      obtain ⟨j,r,s⟩ := ih (v:=w) (by simpa only [snoc,mul_zero,add_zero] using p) nz
      exact ⟨j,by omega,s⟩
    exact ⟨k,Nat.lt_succ_self k,shorten p e⟩

end WilliamsSSE.Paper.Orbit
end
