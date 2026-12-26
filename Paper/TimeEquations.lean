import Paper.TimeDelay

/-! # Signed lag identities and nonnegative column tests -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams.PositiveDelay
variable {m l t r : X → ℕ} {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {B : ∀ x, Matrix (Fin (n x)) (Fin (n x)) ℕ}
  {R : ∀ x, Pivot.Z (m x) (n x)} {V : ∀ x, Pivot.Z (n x) (m x)}

theorem Entries.checkSigned (p : Entries Γ fun x => ints (A x)) (q : Entries Γ fun x => ints (B x))
    (w : Entries Γ R) (y : Entries Γ V) (u : Brief Γ m) (s : Brief Γ n) (j : Brief Γ l) :
    Test Γ fun x => PosLag.checkSigned (A x) (B x) (R x) (V x) (l x) = true := by
  have e := (p.mul w u).test (w.mul q s) u s
  have f := (q.mul y s).test (y.mul p u) s u
  have a := (w.mul y s).test (p.pow j u) u u
  have b := (y.mul w u).test (q.pow j s) s s
  exact (e.and (f.and (a.and b))).congr fun _ => decide_eq_true_iff.symm

theorem Entries.checkColumns (p : Entries Γ fun x => ints (A x)) (w : Entries Γ R)
    (u : Brief Γ m) (s : Brief Γ n) (j : Brief Γ a) (k : Brief Γ t) :
    Test Γ fun x => PosLag.checkColumns (A x) (R x) (a x) (t x) = true := by
  simp only [PosLag.checkColumns,decide_eq_true_eq]
  apply s.allFin
  intro Y Δ v i c
  exact (p.pull v).orbitTest ((w.pull v).column c) (u.pull v) (j.pull v) (k.pull v)

end WilliamsSSE.Paper.Fast
end
