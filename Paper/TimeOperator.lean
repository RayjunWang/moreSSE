import Paper.TimeCompare

/-! # Forming the integer Lyapunov system -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Orbit PerronTest
open Matrix
variable {d D h e m k l : X → ℕ} {z : X → ℤ} {V : ∀ x, PerronTest.Square (k x) ℤ}

theorem Entries.operator (p : Entries Γ V) (q : Signed Γ z) (t : Brief Γ k) :
    Table (grid t t) (fun x => linear (z x) (V x)) := by
  intro Y Δ v i j r s
  have a : Known (grid (t.pull v) (t.pull v)) i := r
  have b : Known (grid (t.pull v) (t.pull v)) j := s
  have c := Signed.choose (r.eq s) (.lit 1) (.lit 0)
  refine (((q.pull v).square.mul c).sub
    ((p v b.fst a.fst).mul (p v b.snd a.snd))).congr fun y => ?_
  simp only [linear,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,one_apply,quadratic,of_apply]

theorem Signed.source (p : Signed Γ z) (t : Brief Γ k) :
    Column (grid t t) (fun x => rhs (z x) (k x)) := by
  intro Y Δ v i r
  have a : Known (grid (t.pull v) (t.pull v)) i := r
  refine ((p.pull v).square.mul (Signed.choose (a.fst.eq a.snd) (.lit 1) (.lit 0))).congr
    fun y => ?_
  simp only [rhs,Pi.smul_apply,smul_eq_mul,pack,one_apply]

theorem Entries.solution (p : Entries Γ V) (q : Signed Γ z) (t : Brief Γ k) :
    Entries Γ (fun x => PerronTest.solution (z x) (V x)) := by
  intro Y Δ v i j a b
  have L := (p.operator q t).pull v
  have s := (q.source t).pull v
  have c := grid_known (t.pull v) (t.pull v) a b
  exact L.det.mul (L.cramer c s)

theorem Entries.lead (p : Entries Γ V) (r : Brief Γ n) (s : ∀ x, n x ≤ k x) :
    Signed Γ (fun x => PerronTest.leading (V x) (n x) (s x)) :=
  (p.leading s).det r

end WilliamsSSE.Paper.Fast
end
