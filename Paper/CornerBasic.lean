import Paper.LocalImage

/-! # Evaluating the maps between projective modules at the idempotents -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}

def grid (Λ : Subring E) (e : E) :=
  Λ.toAddSubgroup.comap (part e).subtype.toAddMonoidHom

def base (p : e*e=e) : part e := ⟨e,p⟩

def model (o : Basis (Fin s) ℚ E) (b : Basis (Fin n) ℚ (part e)) :=
  Forms.tuple (ops o 1 e) b

structure Data (Λ : Subring E) (o : Basis (Fin s) ℚ E)
    (e : E) (b : Basis (Fin n) ℚ (part e)) : Prop where
  order : Forms.Integral Λ.toAddSubgroup o
  fixed : e*e=e
  mem : e ∈ Λ
  basis : Forms.Integral (grid Λ e) b

theorem Data.stable (h : Data Λ o e b) : Local.Stable (ops o 1 e) (grid Λ e) := by
  rintro (_|i) v h'
  · exact Λ.mul_mem Λ.one_mem (show v.val ∈ Λ from h')
  · exact Λ.mul_mem (show o i ∈ Λ from h.order.1 i) (show v.val ∈ Λ from h')

theorem Data.represents (h : Data Λ o e b) :
    Local.Represents (ops o 1 e) b (model o b) := Local.realization h.stable h.basis

def array (b : Basis (Fin n) ℚ (part e)) (c : Basis (Fin n) ℚ (part f)) (p : Arrow e f x) :=
  LinearMap.toMatrix b c (act p)

theorem unit (b : Basis (Fin n) ℚ (part e)) (p : e*e=e) : array b b (x:=e) ⟨p,p⟩ = 1 := by
  have h : act (show Arrow e e e from ⟨p,p⟩) = LinearMap.id :=
    LinearMap.ext fun v => Subtype.ext v.property
  rw [array,h,LinearMap.toMatrix_id]

theorem multiply (b : Basis (Fin n) ℚ (part e)) (c : Basis (Fin n) ℚ (part f))
    (a : Basis (Fin n) ℚ (part g)) (p : Arrow e f x) (q : Arrow f g y) :
    array c a q * array b c p = array b a (p.mul q) := by
  have w : (act q).comp (act p) = act (p.mul q) :=
    LinearMap.ext fun v => Subtype.ext (mul_assoc v.val x y)
  rw [array,array,← LinearMap.toMatrix_comp,w]
  rfl

end WilliamsSSE.Paper.Corner
end
