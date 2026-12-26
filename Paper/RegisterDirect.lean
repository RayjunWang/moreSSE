import Paper.RegisterGraphData

/-! # Verifying all integer equations on a directed edge -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
open Address (Label Node base vertices labels tuple matrix)
variable {s N δ : X → ℕ} {u v : ∀ x, Node (s x) (n x) (N x)}
  {a₀ b₀ : ∀ x, Label (n x) (N x)} {w : ∀ x, Option (Fin (s x)) → ℤ}

theorem Entries.divides {M : ∀ x, Board (n x)} (p : Entries Γ M) (q : Can Γ n)
    (e : Can Γ δ) : Test Γ (fun x => Local.Divides (δ x) (M x)) := by
  simp_rw [Local.divides]
  apply q.allFin
  intro Y Δ z i a
  apply (q.pull z).allFin
  intro Z Θ y j b
  exact (Signed.natural (e.read.pull (z.comp y))).dvd (p (z.comp y) (a.pull y) b)

theorem GraphData.direct (p : GraphData Γ s n N d w)
    (a : Index Γ u) (b : Index Γ v) (c : Index Γ a₀) (e : Index Γ b₀) (t : Can Γ δ) :
    Test Γ (fun x => Local.Direct (w x) (d x) (N x) (δ x) (tuple (u x)) (tuple (v x))
      (matrix (a₀ x)) (matrix (b₀ x))) := by
  have y := p.mat c
  have z := p.mat e
  have v₀ := p.size
  have r : Entries Γ fun x => (δ x : ℤ) • (1:Board (n x)) :=
    Entries.one.smul (.natural t.read)
  refine (((Can.lit 0).lt t).and (((t.eq (.lit 1)).or (t.eq p.scale)).and
    (((y.mul z v₀).test r v₀ v₀).and (((z.mul y v₀).test r v₀ v₀).and
    ((p.law a b c).and ((z.mul (p.value a) v₀).divides v₀ t)))))).congr fun x => ?_
  rw [← Address.direct_iff]
  exact ⟨fun ⟨h,k,i,j,l,o⟩ => ⟨h,k,Address.vertex _,Address.vertex _,Address.small _,
    Address.small _,i,j,l,o⟩,fun e => ⟨e.size,e.allowed,e.left,e.right,e.law,e.clears⟩⟩

end WilliamsSSE.Paper.Machine
end
