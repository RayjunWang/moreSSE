import Paper.ReadableTable

/-! # Changing the domain of a bit query -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

def Query.into (v : Query Δ Γ) (e : ∀ y, S (v y)) : Query Δ (Γ.sub S) :=
  ⟨fun y => ⟨v y,e y⟩,v.same,v.read,v.layers,v.scope⟩

theorem Test.read_branch (s : Test Γ S) (p : Read (Γ.sub S) (fun x => f x))
    (q : Read (Γ.sub fun x => ¬ S x) (fun x => f x)) : Read Γ f := by
  classical
  obtain ⟨a,r,b⟩ := p.width
  obtain ⟨c,t,d⟩ := q.width
  let g (x : X) := if e : S x then a ⟨x,e⟩ else c ⟨x,e⟩
  have h : Can Γ g := by
    apply s.branch
    · exact r.congr fun x => by unfold g;rw [dif_pos x.property]
    · exact t.congr fun x => by unfold g;rw [dif_neg x.property]
  refine ⟨⟨g,h,fun x => ?_⟩,?_⟩
  · unfold g
    split
    next e => exact b ⟨_,e⟩
    next e => exact d ⟨_,e⟩
  intro Y Δ v i k
  apply (s.pull v).branch
  · let w := Query.incl Δ fun y => S (v y)
    exact p.access ((v.comp w).into fun y => y.property) (k.pull w)
  · let w := Query.incl Δ fun y => ¬ S (v y)
    exact q.access ((v.comp w).into fun y => y.property) (k.pull w)

theorem Read.recur (p : Can Γ a) (t : Small Γ.size fun x => 2^a x)
    (r : Can Γ b) (e : ∀ x j, j≤a x → u x j < 2^b x)
    (s : Read Γ (fun x => u x 0))
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ},
      Can Δ l → (∀ y, l y < a (v y)) → Read Δ (fun y => u (v y) (l y)) →
      Read Δ (fun y => u (v y) (l y+1))) :
    Read Γ (fun x => u x (a x)) := by
  refine Read.table (u:=fun x j _ => u x j) (D:=fun _ _ i => i=0)
    p t (.lit 1) r (.lit 0) (fun _ => rfl) (fun x j i t z => ⟨z ▸ Nat.zero_lt_one,e _ _ t⟩) ?_
  intro Y Δ v l i b₀ _ d _ prior
  apply b₀.zero.read_branch
  · let w := Query.incl Δ fun y => l y=0
    exact (s.pull (v.comp w)).congr fun y => congrArg (u (v y)) y.property.symm
  · let w := Query.incl Δ fun y => l y≠0
    have g (y) : 0<l (w y) := Nat.pos_of_ne_zero y.property
    have j := (b₀.pull w).sub (.lit 1)
    have z := prior w (.lit 0) g (fun _ => rfl)
    refine (h (v.comp w) j (fun y => ?_) z).congr fun y =>
      congrArg (u (v y)) (Nat.sub_add_cancel (g y))
    change l (w y)-1 < a (v (w y))
    have := g y
    have := d (w y)
    omega

end WilliamsSSE.Paper.Machine
end
