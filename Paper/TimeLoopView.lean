import Paper.TimeView

/-! # Polynomial iteration with the index and accumulator as parameters -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

variable {u : X → ℕ → ℕ}

theorem Can.fold (p : Can Γ a) (t₀ : Short Γ a) (q : Can Γ (fun x => u x 0))
    (s : ∃ g, Small Γ.size g ∧ ∀ x i, i ≤ a x → u x i ≤ g x)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
      Can Δ i → (∀ y, i y < a (v y)) → Can Δ (fun y => u (v y) (i y)) →
      Can Δ (fun y => u (v y) (i y+1))) :
    Can Γ (fun x => u x (a x)) := by
  obtain ⟨g,b₀,o⟩ := s
  let Z := Σ x : X, Fin (a x)
  let w (z : Z) := u z.1 z.2.val
  have k : Small (fun z : Z => Γ.size z.1) (fun z => z.2.val) :=
    (p.bound.after Sigma.fst).mono fun z => z.2.isLt.le
  have d : Small (fun z : Z => Γ.size z.1) w :=
    (b₀.after Sigma.fst).mono fun z => o z.1 _ z.2.isLt.le
  let Θ : View Z :=
    ⟨_,_, (Γ.bound.after Sigma.fst).pair (k.pair d)⟩
  have t : Can Θ (fun z => Γ.tag z.1) :=
    Can.tag.left.congr fun z => congrArg Prod.fst (Nat.unpair_pair _ _)
  let j : Query Θ Γ := ⟨Sigma.fst,fun _ => rfl,t⟩
  have e : Can Θ (fun z => Nat.pair z.2.val (w z)) :=
    Can.tag.right.congr fun z => congrArg Prod.snd (Nat.unpair_pair _ _)
  have it : Can Θ (fun z => z.2.val) :=
    e.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair _ _)
  have ac : Can Θ w := e.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair _ _)
  have g₁ := h j it (fun z => z.2.isLt) ac
  refine ⟨p.program.fold t₀ (u:=u) q.program b₀ o ?_⟩
  intro hs acc i
  have v := Can.tag (Γ:=Γ)
  have e' := v.program.inside (d:=a) (u:=u) hs
  exact (e'.pair (i.pair acc)).compose g₁.program

end WilliamsSSE.Paper.Fast
end
