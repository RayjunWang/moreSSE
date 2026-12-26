import Paper.CornerGroup

/-! # Loop products in the order of the matrix labels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Corner
open WilliamsSSE.Order WilliamsSSE.Lattice Module Matrix
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E}
  {e f g x y z t : E} {n s d k : ℕ} {o : Basis (Fin s) ℚ E}
  {b : Basis (Fin n) ℚ (part e)} {c : Basis (Fin n) ℚ (part f)}
  {X Y : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}
variable {O : Object Λ z e}

omit [Algebra ℚ E] in
@[ext] theorem Loop.ext {p q : Loop O} (h : p.val.forward=q.val.forward) : p=q := by
  cases p
  cases q
  exact congrArg Loop.mk (Pair.ext h)

omit [Algebra ℚ E] in
instance (O : Object Λ z e) : Group (Loop O) where
  one := ⟨Pair.self z O.idemp O.mem⟩
  mul x y := ⟨y.val.join O.central x.val⟩
  inv x := ⟨x.val.flip⟩
  one_mul x := Loop.ext x.val.src.dst
  mul_one x := Loop.ext x.val.src.src
  mul_assoc x y a := Loop.ext (mul_assoc a.val.forward y.val.forward x.val.forward).symm
  inv_mul_cancel x := Loop.ext x.val.left

def projection (O : Object Λ z e) (b : Basis (Fin n) ℚ (part e)) : Loop O →* Local.Mat n where
  toFun x := x.val.matrix b b
  map_one' := unit b O.idemp
  map_mul' x y := (multiply b b b y.val.src x.val.src).symm

theorem faithful (O : Object Λ z e) (b : Basis (Fin n) ℚ (part e)) :
    Function.Injective (projection O b) := by
  intro x y h
  exact Loop.ext (unique O.idemp ((LinearMap.toMatrix b b).injective h))

theorem projects (O : Object Λ z e) (u : Data Λ o e b) (h : z ∈ Λ) :
    Local.Projects (Local.coeff o z) (model o b) (projection O b) := by
  intro A
  constructor
  · rintro ⟨p,rfl⟩
    exact ⟨_,p.val.iso u u h O.central⟩
  rintro ⟨B,t⟩
  obtain ⟨r,rfl,_⟩ := (exact_pair u u h O.central).mp t
  exact ⟨⟨r⟩,rfl⟩

end WilliamsSSE.Paper.Corner
end
