import Paper.RegisterStored
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Conjugating a matrix procedure by a labelling -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {I J K L : X → Type} {r s : X → ℤ}
  {U V : ∀ x, Matrix (I x) (J x) ℤ} {W : ∀ x, Matrix (J x) (K x) ℤ}

open Matrix
variable [∀ x, Fintype (I x)] [∀ x, DecidableEq (I x)] {D : ∀ x, Matrix (I x) (I x) ℤ}

def serialize (I : Type) [Fintype I] [DecidableEq I] :=
  reindexRingEquiv ℤ (Fintype.equivFin I)

theorem Stored.encode (p : Stored Γ D) (t : Few Γ I) :
    Compact Γ (fun x => serialize (I x) (D x)) :=
  (p.submatrix (fun x => (Fintype.equivFin (I x)).symm)
    (fun x => (Fintype.equivFin (I x)).symm)).compact t t

theorem Stored.decode (t : Few Γ I)
    (p : Compact Γ (fun x => serialize (I x) (D x))) : Stored Γ D := by
  have h : Stored Γ (fun x => (serialize (I x)).symm (serialize (I x) (D x))) :=
    (p.store t t).submatrix (fun x => (Fintype.equivFin (I x)))
      (fun x => (Fintype.equivFin (I x)))
  exact h.congr fun _ => RingEquiv.symm_apply_apply ..

theorem Stored.pow (p : Stored Γ D) (k : Small Γ.size a) (t : Few Γ I) :
    Stored Γ (fun x => D x^a x) := by
  apply decode t
  simp only [map_pow]
  exact (p.encode t).pow k t

theorem Stored.prod {u : ∀ x, List (Matrix (I x) (I x) ℤ)}
    (s : Few Γ I) (t : Short Γ (fun x => (u x).length))
    (p : Stored (positions Γ (fun x => (u x).length)) (fun z => (u z.1).get z.2)) :
    Stored Γ (fun x => (u x).prod) := by
  apply decode s
  simp only [map_list_prod]
  let v (x : X) := (u x).map (serialize (I x))
  have b : Short Γ (fun x => (v x).length) := by simpa [v] using t
  let g : Positions (fun x => (v x).length) → Positions (fun x => (u x).length) :=
    fun z => ⟨z.1,z.2.val,by simpa [v] using z.2.isLt⟩
  refine Compact.prod (u:=v) s b ?_
  have e := (p.after g).encode (I:=fun z : Positions (fun x => (v x).length) => I z.1)
    (s.after (Sigma.fst : Positions (fun x => (v x).length) → X))
  exact Compact.congr e fun z => by simp [v,g]

end WilliamsSSE.Paper.Machine
end
