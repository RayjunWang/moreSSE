import Paper.RegisterOutputs
import Paper.PivotGreedy

/-! # Readable inner inverses from selected rows and columns -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {I J K L : X → Type} {r s : X → ℤ}
  {U V : ∀ x, Matrix (I x) (J x) ℤ} {W : ∀ x, Matrix (J x) (K x) ℤ}
open Matrix
variable {m k : X → ℕ} {A : ∀ x, Pivot.Z (m x) (n x)}

theorem Few.fin (p : Short Γ m) : Few Γ (fun x => Fin (m x)) := by simpa [Few] using p

theorem Few.prod [∀ x, Fintype (I x)] [∀ x, Fintype (J x)] (p : Few Γ I) (q : Few Γ J) :
    Few Γ (fun x => I x × J x) := by simpa [Few] using p.mul q

theorem Few.sum [∀ x, Fintype (I x)] [∀ x, Fintype (J x)] (p : Few Γ I) (q : Few Γ J) :
    Few Γ (fun x => I x ⊕ J x) := by simpa [Few] using p.add q

theorem Compact.inner (t : Short Γ m) (p : Compact Γ A) (s : Short Γ n) :
    ∃ W : ∀ x, Pivot.Z (n x) (m x), ∃ r : X → ℤ, Compact Γ W ∧ Brief Γ r ∧
      (∀ x, r x≠0) ∧ ∀ x, A x*W x*A x = r x • A x := by
  let q (x : X) := Pivot.select (A x)
  have k : Short Γ (fun x => (q x).k) := t.mono fun x => Pivot.Panel.size (Pivot.selected (A x)).1
  have v : Compact Γ (fun x => (q x).block (A x)) :=
    ((p.store t s).submatrix (fun x => (q x).rows) (fun x => (q x).cols)).compact k k
  have h : Compact Γ (fun x => (1 : Pivot.Z (n x) (n x)).submatrix id (q x).cols) :=
    (Stored.one.submatrix (fun _ => id) (fun x => (q x).cols)).compact s k
  have g : Compact Γ (fun x => (1 : Pivot.Z (m x) (m x)).submatrix (q x).rows id) :=
    (Stored.one.submatrix (fun x => (q x).rows) (fun _ => id)).compact k t
  exact ⟨_,_,(h.mul (v.adj k) k).mul g k,v.det k,fun x => (Pivot.selected (A x)).1,
    fun x => Pivot.local_inverse (Pivot.selected (A x)).1 (Pivot.selected (A x)).2⟩

theorem Stored.inner [∀ x, Fintype (I x)] [∀ x, Fintype (J x)]
    (t : Few Γ I) (p : Stored Γ U) (s : Few Γ J) :
    ∃ W : ∀ x, Matrix (J x) (I x) ℤ, ∃ r : X → ℤ, Stored Γ W ∧ Brief Γ r ∧
      (∀ x, r x≠0) ∧ ∀ x, U x*W x*U x = r x • U x := by
  let e (x : X) := Fintype.equivFin (I x)
  let f (x : X) := Fintype.equivFin (J x)
  have h := (p.submatrix (fun x => (e x).symm) (fun x => (f x).symm)).compact t s
  obtain ⟨W,r,u,v,a,b⟩ := h.inner t s
  refine ⟨_,r,(u.store s t).submatrix (fun x => f x) (fun x => e x),v,a,?_⟩
  intro x
  have z := congrArg (fun M : Pivot.Z (Fintype.card (I x)) (Fintype.card (J x)) =>
    M.submatrix (e x) (f x)) (b x)
  rw [submatrix_mul _ _ (e x) (e x) (f x) (e x).bijective,
    submatrix_mul _ _ (e x) (f x) (e x) (f x).bijective] at z
  have g : ((U x).submatrix (e x).symm (f x).symm).submatrix (e x) (f x) = U x := by
    rw [submatrix_submatrix,Equiv.symm_comp_self,Equiv.symm_comp_self,submatrix_id_id]
  rw [g] at z
  exact z.trans (congrArg (r x • ·) g)

end WilliamsSSE.Paper.Machine
end
