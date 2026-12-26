import Paper.TimeSelect

/-! # Computing the scaled inverse from the selected minor -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Matrix
open Pivot (Panel)
open Machine.Binary (encode)
variable {m k : X → ℕ} {A : ∀ x, Pivot.Z (m x) (n x)}
  {p : ∀ x, Panel (m x) (n x)}

theorem Available.embed (w : Available Γ p)
    {M : ∀ x, Pivot.Z (p x).k (p x).k} (t : Entries Γ M) :
    Entries Γ fun x => Pivot.embed (p x).rows (p x).cols (M x) := by
  have u : Entries Γ fun x => (1 : Pivot.Z (n x) (n x)).submatrix id (p x).cols := by
    intro Y Δ v i j a b
    exact Entries.one (n:=n) v a (w.cols v b)
  have h : Entries Γ fun x => (1 : Pivot.Z (m x) (m x)).submatrix (p x).rows id := by
    intro Y Δ v i j a b
    exact Entries.one (n:=m) v (w.rows v a) b
  exact (u.mul t w.length).mul h w.length

theorem Entries.pivot (u : Entries Γ A) (r : Brief Γ m) (s : Brief Γ n) :
    Entries Γ (fun x => (Pivot.selectedInverse (A x)).1) ∧
    Signed Γ (fun x => (Pivot.selectedInverse (A x)).2) := by
  have t := u.select r s
  have q := t.block u
  exact ⟨t.embed (q.adj t.length),q.det t.length⟩

end WilliamsSSE.Paper.Fast
end
