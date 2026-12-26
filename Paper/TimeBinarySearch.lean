import Paper.TimePhase

/-! # A polynomial-bit bound and an arbitrary threshold predicate -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Matrix Williams.PositiveDelay
variable {m : X → ℕ} {s : ∀ x, Fin (n x) → ℕ}

theorem Can.search (p : Can Γ a) (e : ∀ x, f x ≤ a x)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
      Can Δ i → Test Δ (fun y => i y ≤ f (v y))) : Can Γ f := by
  refine ⟨p.program.boundary e ?_⟩
  intro Y o s i lift t
  have u := lift (Can.tag (Γ:=Γ)).program
  let Δ : View Y := ⟨_,_,u.bound.pair t.bound⟩
  have r : Can Δ fun y => Γ.tag (o y) :=
    Can.tag.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair ..)
  have b : Can Δ i := Can.tag.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair ..)
  let v : Query Δ Γ := ⟨o,fun _ => rfl,r⟩
  exact (u.pair t).compose ((h v b).ite (.lit 0) (.lit 1)).program

theorem Brief.supValues (p : Brief Γ n)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, Fin (n (v y))},
      Index Δ i → Can Δ (fun y => s (v y) (i y))) :
    Can Γ (fun x => univ.sup (s x)) := by
  refine (p.sumFin h).search ?_ ?_
  · intro x
    exact Finset.sup_le fun j hj => single_le_sum (fun _ _ => Nat.zero_le _) hj
  intro Y Δ v i c
  have r : Test Δ fun y => ∃ j, i y ≤ s (v y) j := by
    apply (p.pull v).existsFin
    intro Z Θ w j t
    exact (c.pull w).le (h (v.comp w) t)
  refine (c.zero.or r).congr fun y => ?_
  by_cases b : i y=0
  · simp [b]
  rw [Finset.le_sup_iff (show (⊥ : ℕ) < i y from Nat.pos_of_ne_zero b)]
  simp [b]

end WilliamsSSE.Paper.Fast
end
