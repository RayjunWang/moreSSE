import Paper.RegisterWord

/-! # Bounding the entries in every subproduct -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix
variable {u : ∀ x, ℕ → Board (n x)}

theorem Matrices.pad (h : Matrices Γ a u) (p : Can Γ a) (v : Query Δ Γ)
    {i : Y → ℕ} (t : Can Δ i) :
    Entries Δ (fun y => paddedWord (u (v y)) (a (v y)) (i y)) := by
  apply Entries.branch (t.lt (p.pull v))
  · let w := Query.incl Δ fun y => i y<a (v y)
    refine (h (v.comp w) (t.pull w) fun y => y.property).congr ?_
    intro y
    simp only [paddedWord,if_pos y.property]
    rfl
  · apply Entries.one.congr
    intro y
    simp only [paddedWord,if_neg y.property]

theorem Matrices.width (h : Matrices Γ a u) (p : Can Γ a) (q : Can Γ n) :
    ∃ b, Can Γ b ∧ ∀ x j, Pivot.Small (b x) (paddedWord (u x) (a x) j) := by
  have g : ∃ b, Can Γ b ∧ ∀ x (i : Fin (a x)), Pivot.Small (b x) (u x i) := by
    refine p.envelope (S:=fun x i b => Pivot.Small b (u x i))
      (fun _ _ _ _ s e => s.weaken e) ?_
    intro Y Δ v i t
    obtain ⟨b,c,r⟩ := (h v t.can fun _ => Fin.isLt _).width (q.pull v) (q.pull v)
    exact ⟨_,c,fun y k l => (r y k l).le⟩
  obtain ⟨b,c,r⟩ := g
  refine ⟨b,c,fun x i => ?_⟩
  unfold paddedWord
  split
  next e => exact r x ⟨i,e⟩
  next _ => exact (Pivot.unit _).weaken (Nat.zero_le _)

end WilliamsSSE.Paper.Machine
end
