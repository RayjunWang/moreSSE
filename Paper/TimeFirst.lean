import Paper.TimeCartesian

/-! # Polynomial-time search with a specified first match -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
open scoped Classical
variable {S : ∀ x, Fin (n x) → Prop}

variable {I : X → Type} {e : ∀ x, Fin (n x) ≃ I x} {P : ∀ x, I x → Bool}

def firstValue (e : ∀ x, Fin (n x) ≃ I x) (P : ∀ x, I x → Bool) (x : X) :=
  (List.ofFn (e x)).find? (P x)

theorem Brief.findCase (r : Brief Γ n)
    (p : Filtered Γ fun x i => P x (e x i)=true) (q : Can Γ b)
    (t : ∀ x, firstValue e P x=none → b x=f x)
    (s : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, Fin (n (v y))},
      Index Δ i → (∀ y, firstValue e P (v y)=some (e (v y) (i y))) → Can Δ fun y => f (v y)) :
    Can Γ f := by
  let S x i := firstValue e P x = some (e x i)
  have u : Filtered Γ S := by
    intro Y Δ v i c
    have a : Test Δ (fun y => ∀ j, j < i y → ¬ P (v y) (e (v y) j)=true) := by
      apply (r.pull v).allFin
      intro Z Θ w j g
      exact (g.lt (c.pull w)).imp (p (v.comp w) g).not
    exact ((p v c).and a).congr fun y =>
      (List.find?_ofFn_eq_some_of_injective (e (v y)).injective).symm
  have h : Test Γ fun x => ∃ i, S x i := by
    apply r.existsFin
    intro Y Δ v i c
    exact u v c
  apply h.branch
  · let v := Query.incl Γ (fun x => ∃ i, S x i)
    have unique (y) (i j : Fin (n (v y))) (a : S (v y) i) (b : S (v y) j) :
        i=j := (e (v y)).injective (Option.some.inj (a.symm.trans b))
    obtain ⟨i,k,a⟩ := (u.pull v).pick (r.pull v) (fun y => y.property) unique
    exact s v k a
  let v := Query.incl Γ (fun x => ¬∃ i, S x i)
  refine (q.pull v).congr fun y => t _ ?_
  cases a : firstValue e P (v y) with
  | none => rfl
  | some j =>
    exact (y.property ⟨(e (v y)).symm j,a.trans
      (congrArg some ((e (v y)).apply_symm_apply j).symm)⟩).elim

end WilliamsSSE.Paper.Fast
end
