import Paper.FibreTrim

/-! # Paired elementary words in the original matrix order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fibre
open Williams Williams.Restriction Williams.Restriction.Stable Matrix
open Williams.Congruence (Displays extend)
open Williams.Stability (pad)
open Williams.Depth (Word)
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R}
variable (φ : R →+* S)

/-- The factors occur in the same order at the same positions. The
two entries at each position have the same image under φ. -/
inductive Parallel (φ : R →+* S) : Matrix n n R → Matrix n n R → Prop
  | empty : Parallel φ 1 1
  | step (i j : n) (ne : i ≠ j) (x y : R) (h : φ x = φ y) :
      Parallel φ (1 + Matrix.single i j x) (1 + Matrix.single i j y)
  | join {A B C D : Matrix n n R} : Parallel φ A B → Parallel φ C D → Parallel φ (A*C) (B*D)

theorem letters {X : Matrix n n (dbl φ)} (p : Depth.Word 1 X) :
    Parallel φ ((fst φ).mapMatrix X) ((snd φ).mapMatrix X) := by
  induction p with
  | empty => rw [map_one,map_one]; exact .empty
  | step i j ne a =>
    have g (ψ : dbl φ →+* R) :
        ψ.mapMatrix (1+Matrix.single i j a) = 1 + Matrix.single i j (ψ a) := by
      rw [map_add,map_one]
      exact congrArg (1 + ·) (Matrix.map_single _ _ _ ψ)
    rw [one_mul,g,g]
    exact .step i j ne _ _ (agrees φ a)
  | join _ _ ih gh => rw [map_mul,map_mul]; exact ih.join gh

theorem lifts (l : n ↪ ℕ) (p : Parallel φ A B) :
    ∃ z w, Displays l z A ∧ Displays l w B ∧ push φ z = push φ w := by
  induction p with
  | empty => exact ⟨1,1,.one _,.one _,rfl⟩
  | step i j ne x y h =>
    refine ⟨_,_,.elementary l ne x,.elementary l ne y,?_⟩
    rw [push_root,push_root,h]
  | join _ _ ih gh =>
    obtain ⟨z,w,p,q,r⟩ := ih
    obtain ⟨u,v,s,t,a⟩ := gh
    exact ⟨_,_,p.mul s,q.mul t,by rw [map_mul,map_mul,r,a]⟩

end WilliamsSSE.Paper.Fibre
end
