import Paper.SignedMaps

/-!
# Row and column duality for arbitrary stationary maps

All delays in Section 2 are preserved by transposition. The same
literal matrix equations in opposite order describe equality, and the
correspondence reverses composition.
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)

variable {m n r : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}

abbrev Maps (A : Mat m m) (B : Mat n n) :=
  {F : D B →ₗ[ℤ] D A // ∀ z, F (time B z) = time A (F z)}

structure Entry (A : Mat m m) (B : Mat n n) where
  U : ZMat m n
  level : ℕ
  comm : ints A*U = U*ints B

def chain (f : Maps A B) (g : Maps B C) : Maps A C :=
  ⟨f.val.comp g.val,fun z => by simp only [LinearMap.comp_apply,f.property,g.property]⟩

namespace Entry

def apply (x : Entry A B) : D B →ₗ[ℤ] D A :=
  Module.DirectLimit.lift ℤ ℕ _ (bond B)
    (fun i => (atLevel A (i+x.level)).comp (toLin' x.U)) (by
      intro i j hij v
      simp only [bond,LinearMap.comp_apply,toLin'_apply,mulVec_mulVec,ints_pow,← intertwine x.comm]
      have hh := raise_to (A:=A) (i+x.level) (j+x.level) (by omega) (x.U *ᵥ v)
      rw [Nat.add_sub_add_right,mulVec_mulVec,ints_pow] at hh
      exact hh)

theorem spec (x : Entry A B) : Describes x.apply x.U x.level :=
  fun _ _ => Module.DirectLimit.lift_of _ _ _

def hom (x : Entry A B) : Maps A B :=
  ⟨x.apply,fun z => by
    obtain ⟨i,v,rfl⟩ := represent z
    rw [time_at,x.spec,x.spec,time_at,Nat.add_right_comm]⟩

theorem onto (f : Maps A B) : ∃ x : Entry A B, x.hom = f := by
  obtain ⟨U,a,e,h⟩ := signed_matrix _ f.property
  let x : Entry A B := ⟨U,a,e⟩
  exact ⟨x,Subtype.ext (x.spec.unique h)⟩

theorem eq_iff (x y : Entry A B) :
    x.hom = y.hom ↔ ∃ i j, x.level+i = y.level+j ∧ ints A ^ i*x.U = ints A ^ j*y.U :=
  Subtype.ext_iff.trans (x.spec.eq_iff y.spec)

def flip (x : Entry A B) : Entry Bᵀ Aᵀ where
  U := x.Uᵀ
  level := x.level
  comm := by
    change (ints B)ᵀ*x.Uᵀ = x.Uᵀ*(ints A)ᵀ
    rw [← transpose_mul,← transpose_mul,x.comm]

theorem flip_onto (y : Entry Bᵀ Aᵀ) : ∃ x : Entry A B, x.flip = y := by
  have h : ints A*y.Uᵀ = y.Uᵀ*ints B := by
    apply Matrix.transpose_inj.mp
    rw [transpose_mul,transpose_mul,transpose_transpose]
    exact y.comm.symm
  exact ⟨⟨_,y.level,h⟩,by cases y; rfl⟩

theorem eq_flip (x y : Entry A B) : x.flip.hom = y.flip.hom ↔ x.hom = y.hom := by
  rw [eq_iff,eq_iff]
  apply exists_congr
  intro i
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  change (ints B)ᵀ^i * x.Uᵀ = (ints B)ᵀ^j * y.Uᵀ ↔ _
  rw [intertwine x.comm,intertwine y.comm,← transpose_pow,← transpose_pow,
    ← transpose_mul,← transpose_mul,transpose_inj]

def product (x : Entry A B) (y : Entry B C) : Entry A C where
  U := x.U * y.U
  level := x.level+y.level
  comm := by rw [← Matrix.mul_assoc,x.comm,Matrix.mul_assoc,y.comm,Matrix.mul_assoc]

theorem hom_product (x : Entry A B) (y : Entry B C) :
    (x.product y).hom = chain x.hom y.hom := by
  apply Subtype.ext
  apply LinearMap.ext
  intro z
  obtain ⟨i,v,rfl⟩ := represent z
  change (x.product y).apply (atLevel C i v) = x.apply (y.apply (atLevel C i v))
  rw [(x.product y).spec,y.spec,x.spec,mulVec_mulVec]
  simp only [product,Nat.add_assoc,Nat.add_comm x.level y.level]

theorem flip_product (x : Entry A B) (y : Entry B C) :
    (x.product y).flip = y.flip.product x.flip := by
  simp only [product,flip,transpose_mul,Nat.add_comm x.level y.level]

end Entry

def onRows (f : Maps A B) : Maps Bᵀ Aᵀ := (Entry.onto f).choose.flip.hom

theorem onRows_hom (x : Entry A B) : onRows x.hom = x.flip.hom :=
  (Entry.eq_flip _ _).mpr (Entry.onto x.hom).choose_spec

/-- Equation (2.2), with the row space treated as columns for the transpose. -/
def duality (A : Mat m m) (B : Mat n n) : Maps A B ≃ Maps Bᵀ Aᵀ :=
  Equiv.ofBijective onRows (by
    constructor
    · intro f g
      obtain ⟨x,rfl⟩ := Entry.onto f
      obtain ⟨y,rfl⟩ := Entry.onto g
      rw [onRows_hom,onRows_hom,Entry.eq_flip]
      exact id
    · intro f
      obtain ⟨y,rfl⟩ := Entry.onto f
      obtain ⟨x,rfl⟩ := Entry.flip_onto y
      exact ⟨x.hom,onRows_hom x⟩)

theorem dual_composition (f : Maps A B) (g : Maps B C) :
    duality A C (chain f g) = chain (duality B C g) (duality A B f) := by
  obtain ⟨x,rfl⟩ := Entry.onto f
  obtain ⟨y,rfl⟩ := Entry.onto g
  change onRows (chain _ _) = chain (onRows _) (onRows _)
  rw [← Entry.hom_product,onRows_hom,onRows_hom,onRows_hom,Entry.flip_product,
    Entry.hom_product]

end WilliamsSSE.Paper.Stationary
end
