import Paper.SmallThird

/-! # Computing the stabilizer of the scalar endpoint from a marked partner -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SmallGraphs
open Williams WilliamsSSE.Bridge Polynomial
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols
variable {N n j m k : ℕ} {u v z : Z} {R : Type} [CommRing R]
open Factorial
open Williams.PositiveDelay
variable {i d h : ℕ}

open Matrix Williams.StationaryTriangles
variable {M : Type} [AddCommGroup M] [Module Z M]
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {K : Type} [CommSemiring K]
open Williams.Components hiding drop
open Williams.Subdivision
variable {G : ℕ → Matrix I I ℕ}
variable {S : ℕ → Matrix Slot Slot ℕ} {p : ℕ → ℕ} {V : M2} {f : Z} {s : Slot → Z}
open Williams.Congruence Filter WilliamsSSE.Delay
open WilliamsSSE.Rotation (ids)
variable {a b : SG.Vector N} {H : ℕ}
variable {l : List ℕ} {c : PairTable}
open WilliamsSSE.Periods
open Stationary

theorem Data.model (x : Data m p s S V a) (g : Base N m p s f) :
    ∃ y : Fin (m+1) → Renewal.Space f, Model (turn (ints (scalar m p))) y := by
  obtain ⟨H,h⟩ := Delay.fits (x.initial g)
  let o := (Fintype.equivFin (Site H Slot)).symm
  obtain ⟨A,r,l⟩ := enlarge x.read x.blank h o
  have u := Calm.numbered (Delay.model h (recorded g.den x.word.whole_det).1) o
  rw [← l] at u
  obtain ⟨_,v⟩ := word_of_sse (r.rev.join (reorder (numbering m) (front m S)))
  exact ⟨_,((Route.forward _ v).model u).lag x.lag_numbered⟩

theorem Data.action (x : Data m p s S V a) (g : Base N m p s f)
    (y : Stationary.Actions (scalar m p) (scalar m p)) : value N y=0 := by
  obtain ⟨r,rfl⟩ := cases_action y
  obtain ⟨_,q⟩ := x.model g
  have h := g.bound.same g.constant q (q.lag r.lag)
  obtain ⟨j,z⟩ := adjust_price (l:=0) q (by rw [pow_zero,one_smul]) (chosen_spec N r)
  rw [value_of_cost (x:=r) (chosen_spec N r),← z,QuotientAddGroup.eq_zero_iff]
  exact AddSubgroup.add_mem _ h ((SG.group _ _).nsmul_mem (tick_mem _ _) j)

theorem Data.stabilizer (x : Data m p s S V a) (g : Base N m p s f) :
    Partners.stabilizer (scalar m p) N = SG.group (scalar m p) N := by
  refine le_antisymm ?_ Partners.contains
  rintro z ⟨y,e⟩
  exact (QuotientAddGroup.eq_zero_iff _).mp (e.symm.trans (x.action g y))

theorem Data.index (x : Data m p s S V a) (g : Base N m p s f)
    (u : SG.Tail (scalar m p) N) :
    Nat.card (Partners.Fibre (scalar m p)) = (SG.group (scalar m p) N).index := by
  rw [Saturation.index (A:=scalar m p) (primitive_reverse g.prim) u,x.stabilizer g]

theorem Data.numbered_primitive (x : Data m p s S V a) (g : Base N m p s f) :
    PrimitiveGraph (larger m S).2 :=
  x.lag_numbered.flip.primitive (Corners.rec_change (reverse_recur x.last) (numbering m))
    (primitive_reverse g.prim)

theorem Data.shifted (x : Data m p s S V a) :
    ShiftEquivalent (smaller m p) (larger m S) :=
  (shift_iff _ _).mpr ⟨2*(m+1),_,_,by omega,x.lag_numbered.flip⟩

theorem nine_base : Base 2 8 (weight nine) (part nine) (denominator nine) := by
  refine ⟨denominator_zero _,denominator_eq _,source_start _,Renewal.primitive band9,?_⟩
  rw [group9]
  exact Theta.two quartic_zero nine_factor

theorem ten_base : Base 3 9 (weight ten) (part ten) (denominator ten) := by
  refine ⟨denominator_zero _,denominator_eq _,source_start _,band10.1,?_⟩
  rw [group10]
  exact fun q u z => third_primary (Theta.three cubic_zero ten_factor q u z)

end WilliamsSSE.Paper.SmallGraphs
end

