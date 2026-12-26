import Paper.TimeMoments

/-! # Bordered Hankel determinants -/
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
variable {u w : X → ℕ → ℤ} {N : X → ℕ}

def ends (p : Brief Γ k) : Labels Γ (fun x => Fin (k x) ⊕ Fin 1) :=
  ⟨_,p.add (.lit 1),fun _ => finSumFinEquiv⟩

theorem bottom_entry (v w : ℕ → ℤ) (r : ℕ) (i j : Fin r ⊕ Fin 1) :
    (if (finSumFinEquiv i).val < r then
      stepDiff v ((finSumFinEquiv i).val+(finSumFinEquiv j).val)
      else w (finSumFinEquiv j).val) = PerronTest.border v r w i j := by
  rcases i with i|i <;> rcases j with j|j
  · simp [PerronTest.border,PerronTest.table]
  · simp [PerronTest.border,add_comm]
  · simp [PerronTest.border]
  · simp [PerronTest.border]

theorem Samples.border (p : Samples Γ u) (q : Samples Γ w) (t : Brief Γ k) :
    Signed Γ (fun x => (PerronTest.border (u x) (k x) (w x)).det) := by
  apply Table.det (D:=ends t)
  intro Y Δ v i j c r
  have z := (t.add (.lit 1)).pull v
  have a := c.index.brief z
  have b := r.index.brief z
  refine (Signed.choose (a.can.lt (t.can.pull v)) (p.diff v (a.add b)) (q v b)).congr
    fun y => bottom_entry _ _ _ (i y) (j y)

end WilliamsSSE.Paper.Fast
end
