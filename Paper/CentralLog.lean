import Paper.CentralParity

/-! # Factorization of a character through a logarithm lattice -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
variable {G L T : Type} [Group G] [AddCommGroup L] [AddCommGroup T]
  {f : G →* Multiplicative L} {χ : G →* Multiplicative T}

def lattice (f : G →* Multiplicative L) : Submodule ℤ L where
  carrier := {u | ∃ x, (f x).toAdd=u}
  zero_mem' := ⟨1,by rw [map_one];rfl⟩
  add_mem' := by
    rintro _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
    exact ⟨x*y,by rw [map_mul];rfl⟩
  smul_mem' := by
    rintro a _ ⟨x,rfl⟩
    exact ⟨x^a,by rw [map_zpow];rfl⟩

theorem respects (p : f.ker ≤ χ.ker) {x y : G} (e : (f x).toAdd=(f y).toAdd) :
    (χ x).toAdd=(χ y).toAdd := by
  have u : f x=f y := Multiplicative.toAdd.injective e
  have t : x/y ∈ f.ker := by rw [MonoidHom.mem_ker,map_div,u,div_eq_one]
  have z := p t
  rw [MonoidHom.mem_ker,map_div,div_eq_one] at z
  rw [z]

theorem addTwo (x y : Multiplicative T) : (x*y).toAdd=x.toAdd+y.toAdd := rfl

def liftLog (p : f.ker ≤ χ.ker) : lattice f →+ T :=
  AddMonoidHom.mk' (fun z => (χ (Classical.choose z.property)).toAdd) (by
    intro x y
    rw [← addTwo,← map_mul]
    apply respects p
    rw [map_mul,addTwo,Classical.choose_spec x.property,
      Classical.choose_spec y.property,Classical.choose_spec (x+y).property]
    rfl)

theorem lift_surjective (p : f.ker ≤ χ.ker) (s : Function.Surjective χ) :
    Function.Surjective (liftLog p) := by
  intro t
  obtain ⟨x,rfl'⟩ := s (Multiplicative.ofAdd t)
  let z : lattice f := ⟨(f x).toAdd,x,rfl⟩
  refine ⟨z,?_⟩
  have a := respects p (x:=Classical.choose z.property) (y:=x) (Classical.choose_spec z.property)
  rw [rfl'] at a
  exact a

end WilliamsSSE.Paper.Central
end
