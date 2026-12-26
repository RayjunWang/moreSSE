import Paper.CollarFixed

/-! # Folding the remote levels has zero price -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Collar
open Williams WilliamsSSE.Delay WilliamsSSE.Calm WilliamsSSE.Bridge Matrix Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {H d N : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M]
variable {E F : Block I} {p : ℤ → Block I} {x y z : ℤ}

omit [Fintype I] in
theorem gate_init (H : ℕ) (F : Block I) :
    gate H F (· < -(H:ℤ))=1 := by
  have e : (fun i : Level H => if i.val < -(H:ℤ) then F else 1) = fun _ => 1 :=
    funext fun i => if_neg (not_lt.mpr (lo i))
  rw [gate,e]
  rfl

theorem next (π : Projection F) (v : ∀ s, 0<s → p s=0)
    (b : ∀ s, s ≤ y → p s=0) (e : F*E=E) (u : x+N≤y) (j : y<0) (w : z ≤ y) :
    Quiet N (core H I)
      (flat H I (altered H p x y E * gate H F (· < z)))
      (flat H I (altered H p x y E * gate H F (· < z+1))) := by
  let A := altered H p x y E
  let D := flat H I (A * gate H F (· < z))
  have t := rises (H:=H) (N:=N) (y:=y) (· = z) (fun _ h => h.le.trans w) π
  have c : Walk (grade π N y) D := by
    rw [show D=flat H I A * flat H I (gate H F (· < z)) by rw [← map_mul]]
    exact walk_mul (walk_changed π v b u E) (rises (· < z) (fun _ ht => ht.le.trans w) π)
  apply Quiet.step t c (keeps (w.trans_lt j))
  · rw [show D=flat H I (A * gate H F (· < z)) by rfl,← map_mul]
    exact congrArg (flat H I) (unchanged π e b w)
  rw [show D=flat H I (A * gate H F (· < z)) by rfl,← map_mul,Matrix.mul_assoc,combine]

theorem sweep (π : Projection F) (v : ∀ s, 0<s → p s=0)
    (b : ∀ s, s ≤ y → p s=0) (e : F*E=E) (u : x+N≤y) (j : y<0) (i : ℕ)
    (h : -(H:ℤ)+i ≤ y+1) :
    Quiet N (core H I) (changed H p x y E)
      (flat H I (altered H p x y E * gate H F (· < -(H:ℤ)+i))) := by
  induction i with
  | zero =>
    rw [Nat.cast_zero,add_zero,gate_init,Matrix.mul_one]
    exact Quiet.refl
  | succ i ih =>
    rw [Nat.cast_succ,← add_assoc]
    exact (ih (by omega)).join (next π v b e u j (by omega))

theorem quiet (π : Projection F) (v : ∀ s, 0<s → p s=0)
    (b : ∀ s, s ≤ y → p s=0) (e : F*E=E) (t : E*F=0)
    (u : x+N≤y) (j : y<0) (l : -(H:ℤ) ≤ y) :
    Quiet N (core H I) (line H p) (changed H p x y E) := by
  have a (E : Block I) (c : F*E=E) (d : E*F=0) :
      Quiet N (core H I) (changed H p x y E)
        (flat H I (form H p * gate H F (· < y+1))) := by
    let i := (y+1+H).toNat
    have w : -(H:ℤ)+i=y+1 := by unfold i;omega
    have q := sweep π v b c u j i w.le
    rw [w,cleared d] at q
    exact q
  have h := a 0 (mul_zero _) (zero_mul _)
  have r : changed H p x y 0=line H p := by
    ext i k
    rw [change]
    simp
  rw [r] at h
  exact h.join (a E e t).symm


end WilliamsSSE.Paper.Collar
end
