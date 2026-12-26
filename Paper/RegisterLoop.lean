import Paper.RegisterView

/-! # Space accounting for iteration with bounded registers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

variable {u : X → ℕ → ℕ}

theorem Can.fold (p : Can Γ a) (q : Can Γ (fun x => u x 0))
    (s : ∃ g, Small Γ.size g ∧ ∀ x i, i < a x → u x i ≤ g x)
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
    (b₀.after Sigma.fst).mono fun z => o z.1 _ z.2.isLt
  let Θ : View Z :=
    ⟨_,_, (Γ.bound.after Sigma.fst).pair (k.pair d),fun z => Γ.env z.1⟩
  have t : Can Θ (fun z => Γ.tag z.1) :=
    Can.tag.left.congr fun z => congrArg Prod.fst (Nat.unpair_pair _ _)
  let j : Query Θ Γ := ⟨Sigma.fst,fun _ => rfl,t,0,fun _ => rfl⟩
  have e : Can Θ (fun z => Nat.pair z.2.val (w z)) :=
    Can.tag.right.congr fun z => congrArg Prod.snd (Nat.unpair_pair _ _)
  have it : Can Θ (fun z => z.2.val) :=
    e.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair _ _)
  have ac : Can Θ w := e.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair _ _)
  obtain ⟨A,r,l⟩ := p
  obtain ⟨B,m,n⟩ := q
  obtain ⟨C,s,y⟩ := h j it (fun z => z.2.isLt) ac
  refine ⟨.loop A B C,r+m+s,fun x => ?_⟩
  rw [eval_add,eval_add]
  refine .loop (u x) ((l x).mono (Nat.pow_le_pow_right (by decide) ?_))
    ((n x).mono (Nat.pow_le_pow_right (by decide) ?_))
    (fun i hi => (y ⟨x,i,hi⟩).mono (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))
  all_goals omega

end WilliamsSSE.Paper.Machine
end
