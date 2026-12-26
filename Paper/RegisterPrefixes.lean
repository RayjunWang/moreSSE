import Paper.RegisterTuples

/-! # All minors of any row prefix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {d m k r : X → ℕ}
open Matrix Minors MinorWeights
variable {A : ∀ x, Matrix (Fin (n x)) (Fin (m x)) ℤ} {c : X → ℕ}
  {u : ∀ x, Fin (n x) → Fin (m x)}

theorem Entries.family (p : Entries Γ A) (q : Can Γ m) (r : ∀ x, 0<m x)
    (v : Can Γ k) (e : Short Γ k) (h : ∀ x, k x≤n x) :
    Listed Γ (fun x => columns (k x) (r x)) (fun x => Minors.family (A x) (h x)) := by
  refine ⟨q.power v e,?_⟩
  intro Y Δ w i s _
  have t := chosen_columns (p:=q.pull w) (fun _ => r _) (e.pull w) s
  exact ((p.pull w).submatrix (PositionsOf.cast fun y => h (w y)) t).det
    (v.pull w) (e.pull w).bound

theorem scalar_known {E : X → ℕ} (v : ∀ x, HasScalar (A x) (u x) (E x))
    (g : ∀ x, E x≠0) (h : ∀ x, k x≤n x) (x : X) :
    Distinguished (Minors.family (A x) (h x)) ((E x)^k x)
      (u x ∘ Fin.castLE (h x)) := ⟨pow_ne_zero _ (g _),scalar_minor (v x) (h x)⟩

theorem Entries.gcd (p : Entries Γ A) (q : Can Γ m) (r : ∀ x, 0<m x)
    (v : Can Γ k) (e : Short Γ k) (h : ∀ x, k x≤n x)
    (b : Can Γ d) (s : Can Γ c) (w : ∀ x, d x≠0)
    (t : ∀ x, HasScalar (A x) (u x) ((d x)^(c x))) :
    Signed Γ fun x => gcds (A x) (k x) := by
  have f (x) : Supported ((d x^c x)^k x) (d x) := by
    rw [← pow_mul]
    exact Supported.power (w x)
  have g := (p.family q r v e h).gcd ((b.read.pow s).pow v) b f
    (scalar_known t (fun _ => pow_ne_zero _ (w _)) h)
  exact (Signed.natural g).congr fun x => (gcds_eq (Z:=A x) (h x)).symm

end WilliamsSSE.Paper.Machine
end
