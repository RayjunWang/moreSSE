import Paper.RegisterAsk

/-! # Uniform iteration of an implicitly represented function -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {u : X → ℕ → ℕ → ℕ} {D : X → ℕ → ℕ → Prop}

theorem Can.table (p : Can Γ a) (t : Small Γ.size fun x => 2^a x)
    (j : Can Γ b) (e : ∀ x, D x (a x) (b x))
    (s : ∃ g, Small Γ.size g ∧ ∀ x l i, l ≤ a x → D x l i →
      i ≤ g x ∧ u x l i ≤ g x)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l i : Y → ℕ},
      Can Δ l → Can Δ i → (∀ y, l y ≤ a (v y)) → (∀ y, D (v y) (l y) (i y)) →
      Prior Δ l (fun y => D (v y)) (fun y => u (v y)) →
      Can Δ (fun y => u (v y) (l y) (i y))) :
    Can Γ (fun x => u x (a x) (b x)) := by
  obtain ⟨g,z,o⟩ := s
  let Z := {z : X × ℕ × ℕ // z.2.1 ≤ a z.1 ∧ D z.1 z.2.1 z.2.2}
  let x (m : Z) := m.val.1
  let l (m : Z) := m.val.2.1
  let i (m : Z) := m.val.2.2
  have r : Small (fun m => Γ.size (x m)) l :=
    (p.bound.after x).mono fun m => m.property.1
  have k : Small (fun m => Γ.size (x m)) i :=
    (z.after x).mono fun m => (o _ _ _ m.property.1 m.property.2).1
  let Θ : View Z := ⟨_,_,(Γ.bound.after x).pair (r.pair k),
    fun m => rows D u (x m) (l m) :: Γ.env (x m)⟩
  have w : Can Θ (fun m => Γ.tag (x m)) :=
    Can.tag.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair _ _)
  let v : Query Θ Γ := ⟨x,fun _ => rfl,w,1,fun _ => rfl⟩
  have y : Can Θ (fun m => Nat.pair (l m) (i m)) :=
    Can.tag.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair _ _)
  have cl : Can Θ l := y.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair _ _)
  have ci : Can Θ i := y.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair _ _)
  have prior' : Prior Θ l (fun m => D (x m)) (fun m => u (x m)) := by
    refine prior (z.pull v) (fun m q _ d => ?_) fun m => ⟨_,rfl⟩
    exact (o (x m) _ q ((Nat.sub_le _ _).trans m.property.1) d).2
  obtain ⟨A,c,ac⟩ := p
  obtain ⟨B,d,bd⟩ := j
  obtain ⟨C,f,cf⟩ := h v cl ci (fun m => m.property.1) (fun m => m.property.2) prior'
  obtain ⟨g₁,gg⟩ := t
  refine ⟨.table A B C,c+d+f+g₁,fun m => ?_⟩
  simp only [eval_add]
  refine .table (rows D u m) (fun _ _ => id)
    ((ac m).mono (Nat.pow_le_pow_right (by decide) (by omega)))
    ((bd m).mono (Nat.pow_le_pow_right (by decide) (by omega)))
    ((gg m).trans (Nat.pow_le_pow_right (by decide) (by omega))) ?_ ⟨e m,rfl⟩
  · rintro h₀ s₀ k r ⟨q,rfl⟩
    exact (cf ⟨(m,h₀,k),s₀,q⟩).mono (Nat.pow_le_pow_right (by decide)
      (show f.eval (Γ.size m) ≤ _ by omega))

end WilliamsSSE.Paper.Machine
end
