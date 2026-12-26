import Paper.FieldScalar

/-! # A list of representatives, one entry per rational primary type -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap Polynomial
variable {M H T K : Type} [AddCommGroup M] [Module ℚ M]
  [AddCommGroup H] [Module ℚ H] [AddCommGroup T] [Module ℚ T]
  {n k N : ℕ} {s : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℚ] H} {g : H →ₗ[ℚ] T} {S : Submodule ℚ M} {v : SG.Vector N}
variable {ι : Type} [Fintype ι] [FiniteDimensional ℚ M]

structure Place where
  K : Type
  [field : Field K]
  [number : NumberField K]
  α : K
  nonzero : α≠0
  integral : IsIntegral ℤ α
  generates : Algebra.adjoin ℚ ({α} : Set K)=⊤

attribute [instance] Place.field Place.number

def Place.poly (a : Place) := minpoly ℚ a.α

def Place.det (a : Place) (s : System M k) : a.K := Primary.primaryDet a.α s.commute_up

def Covers (L : ι → Place) (A : End ℚ M) :=
  ∀ p : ℚ[X], p.Monic → Irreducible p → p ∣ minpoly ℚ A → ∃! i, (L i).poly=p

def Formula (L : ι → Place) (s : System M k) (v : SG.Vector N) : Prop :=
  (∀ i, Allowed (L i).α ((L i).det s)) ∧
    v = ∑ i, xi N (L i).α ((L i).det s)

variable {L : ι → Place}

omit [Fintype ι] [FiniteDimensional ℚ M] in
theorem Covers.dvd {A : End ℚ M} {B : End ℚ H} (h : Covers L A)
    (t : minpoly ℚ B ∣ minpoly ℚ A) : Covers L B :=
  fun p m e u => h p m e (dvd_trans u t)

theorem Place.absent (a : Place) (d : Atom s) [Nontrivial M]
    (e : a.poly≠minpoly ℚ s.time) : a.det s=1 := by
  apply Primary.primaryDet_absent _ s.commute_up
  intro h
  exact e (minpoly.eq_of_irreducible_of_monic d.regular.irreducible h
    (minpoly.monic (LinearMap.isIntegral s.time))).symm

theorem Place.trivial (a : Place) (s : System M k) (t : s.U=1) : a.det s=1 := by
  have q : s.up=1 := congrArg rational t
  unfold Place.det Primary.primaryDet
  simp only [q,baseChange_one]
  exact Primary.value_one _

end WilliamsSSE.Paper.LatticeCharacter
end
