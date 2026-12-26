import Paper.Prescribed
import Paper.Comparison

/-! # The obstruction and the actual relative Steinberg kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Obstruction
open Williams Williams.Components Williams.PositiveDelay
open WilliamsSSE.Signed (Mat Chain)
open Periods Orbits Stationary Decoration
variable {m n l N K : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat l l}
  {e : D B ≃ₗ[ℤ] D A} {f : D C ≃ₗ[ℤ] D B}

abbrev Kernel (h : 0 < N) := Additive (Layers.relativeGroup N h)

/-- A positive unit vector is a rotation. In the paper's symbol basis
this rotation has coordinate minus one. -/
def read (h : 0 < N) : SG.Vector N ≃+ Kernel h where
  toFun v := Additive.ofMul (Layers.encode h v)
  invFun z := ((Layers.coordinates h).symm z.toMul).toAdd
  left_inv v := congrArg Multiplicative.toAdd
    ((Layers.coordinates h).symm_apply_apply (Multiplicative.ofAdd v))
  right_inv z := congrArg Additive.ofMul ((Layers.coordinates h).apply_symm_apply z.toMul)
  map_add' v w := congrArg Additive.ofMul (Layers.encode_add h v w)

def periodic (h : 0 < N) (A : Mat m m) : AddSubgroup (Kernel h) :=
  (SG.group A N).map (read h).toAddMonoidHom

theorem names (h : 0 < N) (A : Mat m m) (z : Kernel h) :
    z ∈ periodic h A ↔ ∃ p : Plan.Match N A A, read h ((SG.plan N).value p) = z := by
  unfold periodic SG.group
  rw [Plan.generated]
  constructor
  · rintro ⟨_,⟨p,rfl⟩,rfl⟩
    exact ⟨p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨_,⟨p,rfl⟩,rfl⟩

theorem read_mem (h : 0 < N) (A : Mat m m) (x : SG.Vector N) :
    read h x ∈ periodic h A ↔ x ∈ SG.group A N := by
  constructor
  · rintro ⟨y,p,q⟩
    exact (read h).injective (show read h y=read h x from q) ▸ p
  exact fun p => ⟨x,p,rfl⟩

theorem common (h : 0 < N) (r : StationaryIso e) :
    periodic h A = periodic h B := by
  have u (d : ℕ) [NeZero d] (x : SG.Vector N) :
      (SG.plan N).allowed A d x ↔ (SG.plan N).allowed B d x := by
    unfold Plan.allowed
    rw [r.periods d]
  simp only [periodic,SG.group,Plan.subgroup,u]

abbrev Values (h : 0 < N) (A : Mat m m) := Kernel h ⧸ periodic h A

/-- The forward word goes from A to B. Its forward rectangle acts from
D B to D A. The intrinsic character here is for the inverse map. -/
def delta (h : 0 < N) (r : StationaryIso e) (p : Plan.Match N A B) : Kernel h :=
  read h ((SG.plan N).value p - vector N r)

def omegaClass (h : 0 < N) (r : StationaryIso e) : Values h A :=
  QuotientAddGroup.mk (read h (-vector N r))

theorem quotient (h : 0 < N) (r : StationaryIso e) (p : Plan.Match N A B) :
    (QuotientAddGroup.mk (delta h r p) : Values h A) = omegaClass h r := by
  have hp : (SG.plan N).value p ∈ SG.group A N := (SG.plan N).value_mem p
  have hz := (QuotientAddGroup.eq_zero_iff _).mpr ((read_mem h _ _).mpr hp)
  rw [delta,sub_eq_add_neg,map_add,QuotientAddGroup.mk_add,hz,zero_add,omegaClass]

end WilliamsSSE.Paper.Obstruction
end
