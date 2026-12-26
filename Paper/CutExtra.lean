import Paper.CutAdvance

/-! # Moving the entrance in the presence of extra edges on the marks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ
variable {A D P : Chart I J}

theorem move_extra (p : Tails A u v) (t : k ≤ u) (h : FiniteList G)
    (g : ∀ i : Matrix I J ℕ, ∀ n, gate i * G n = 0) :
    Carried k o c (fun n => cut A u v n + G n) (fun n => cut A (u+1) v n + G n) 1 1 := by
  have x := add_one (o:=o) (c:=c) (sum_finite (base_finite A u v) h) (A.enter u) u t
  have e : (fun n => base A u v n + G n + pulse (gate (A.enter u)) u n) =
      fun n => cut A u v n + G n := by
    funext n
    rw [cut,add_right_comm]
  have f : reroute u (gate (A.enter u)) (fun n => base A u v n + G n) =
      fun n => cut A (u+1) v n + G n := by
    rw [← advance p]
    funext n
    simp only [reroute,Matrix.mul_add,g,add_zero,add_right_comm (base A u v n) (G n)]
  rw [e,f] at x
  exact x

theorem climb (p : Tails A u v) (t : k ≤ u) (h : FiniteList G)
    (g : ∀ i : Matrix I J ℕ, ∀ n, gate i * G n = 0) (a : ℕ) :
    Carried k o c (fun n => cut A u v n + G n)
      (fun n => cut A (u+a) v n + G n) 1 1 := by
  induction a with
  | zero => exact .id (sum_finite (cut_finite _ _ _) h)
  | succ a ih =>
    exact ih.then_same (move_extra (p.later (Nat.le_add_right u a) le_rfl)
      (by omega) h g)

theorem entrance (p : Tails A u v) (t : k ≤ u) (a : ℕ) :
    Carried k o c (cut A u v) (cut A (u+a) v) 1 1 := by
  simpa only [add_zero] using
    (climb (o:=o) (c:=c) p t (G:=fun _ => 0)
      ⟨0,fun _ _ => rfl⟩ (fun _ _ => Matrix.mul_zero _) a)

theorem exit (p : Tails A u v) (t : k ≤ v) (a : ℕ) :
    Carried k o c (cut A u v) (cut A u (v+a)) 1 1 := by
  have h := (entrance (o:=o) (c:=c) p.turn t a).dual
  rw [cut_flip,cut_flip,transpose_one] at h
  exact h

theorem later (p : Tails A u v) (t : k ≤ u) (z : k ≤ v) (ea : u ≤ a) (eb : v ≤ b) :
    Carried k o c (cut A u v) (cut A a b) 1 1 := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le ea
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le eb
  exact (entrance p t i).then_same (exit (p.later (Nat.le_add_right _ _) le_rfl) z j)

end WilliamsSSE.Paper.Cuts
end
