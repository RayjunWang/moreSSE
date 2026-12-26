import Paper.RegisterLadder

/-! # Both rectangles of the signed word are readable -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Stairs
variable {T U : ∀ x, Board (n x)} {l k : X → ℕ}

theorem Entries.rectangles (p : Entries Γ T) (q : Entries Γ U)
    (r : Can Γ n) (v : Short Γ n) (t : Can Γ k) (a : Can Γ l)
    (j : Can Γ fun x => (T x).det.natAbs) (u : ∀ x, (T x).det≠0) :
    Entries Γ (fun x => forward (Machine.ladder (T x) (U x) (l x)) (k x)) ∧
    Entries Γ (fun x => Stairs.reverse (T x) (Machine.ladder (T x) (U x) (l x)) (k x)) := by
  have w := p.ladder q r v t a j u
  have z := p.ladder q r v (t.add (.lit 1)) a j u
  exact ⟨w.coords z r v.bound,z.coords (p.mul w r) r v.bound⟩

theorem Entries.detRegister (p : Entries Γ T) (r : Can Γ n) (v : Short Γ n)
    (a : Can Γ Γ.size) (b : Short Γ k) (j : ∀ x, Pivot.Small (k x) (T x)) :
    Can Γ fun x => (T x).det.natAbs :=
  (p.det r v.bound).abs.small (((v.add b).mul v).bound.mono fun x =>
    Pivot.det_size (j x) le_rfl) a

end WilliamsSSE.Paper.Machine
end
