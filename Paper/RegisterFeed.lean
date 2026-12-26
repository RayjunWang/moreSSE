import Paper.RegisterCut

/-! # Total oracles for nested register computations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {F : X → Feed}

def Feeds (Γ : View X) (b : X → ℕ) (F : X → Feed) :=
  ∀ j, ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
    Can Δ i → (∀ y, i y ≤ 2^b (v y)) → Can Δ (fun y => F (v y) j (i y))

theorem Feeds.pull (h : Feeds Γ b F) (v : Query Δ Γ) :
    Feeds Δ (fun y => b (v y)) (fun y => F (v y)) :=
  fun j _ _ w _ => h j (v.comp w)

theorem Feeds.pop (h : Feeds Γ b F) : Feeds Γ b (fun x => Machine.pop (F x)) :=
  fun j => h (j+1)

theorem Feeds.push (h : Feeds Γ b F) {u : X → ℕ → ℕ}
    (s : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
      Can Δ i → (∀ y, i y ≤ 2^b (v y)) → Can Δ (fun y => u (v y) (i y))) :
    Feeds Γ b (fun x => stack (u x) (F x)) := by
  rintro (_|j)
  · exact s
  · exact h j

theorem Feeds.pages {w : X → (ℕ → ℕ) → ℕ → ℕ → ℕ}
    (h : Feeds Γ b F) (p : Can Γ f)
    (r : Prior Γ f (fun x _ i => i ≤ 2^b x) (fun x l => Machine.pages (w x) (l+1))) :
    Feeds Γ b (fun x => stack (Machine.pages (w x) (f x)) (F x)) := by
  apply h.push
  intro Y Δ v i a u
  refine (p.pull v).zero.branch ?_ ?_
  · exact (Can.lit 0).congr fun y => by
      rw [show f (v y.val)=0 from y.property,Machine.pages]
  · let t := Query.incl Δ (fun y => ¬f (v y)=0)
    exact (r (v.comp t) (a.pull t) (fun y => Nat.pos_of_ne_zero y.property)
      (fun y => u y.val)).congr fun y => by
        change Machine.pages (w (v y.val)) (f (v y.val)-1+1) (i y.val) = _
        rw [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr y.property)]

end WilliamsSSE.Paper.Machine
end
