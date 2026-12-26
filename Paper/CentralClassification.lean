import Paper.CentralFlat
import Paper.SaturationRealize
import Paper.Coordinates

/-! # A two-class certificate at the second truncation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Central
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat)
open Second Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {n d m p k l : ℕ} {b : Bool} {A : Mat n n}
  {X Y : Matrix (Fin n) (Fin n) ℤ} {R : Type} [CommRing R]
open Stationary
variable {U V B : Mat n n} {a : SG.Vector 2}

structure Classified (A B : Mat n n) : Prop where
  primitive_left : PrimitiveGraph A
  primitive_right : PrimitiveGraph B
  lag_seven : ∃ U V : Mat n n, Lag A B U V 7
  shift : ShiftEquivalent ⟨n,A⟩ ⟨n,B⟩
  separate : ¬SSE ⟨n,A⟩ ⟨n,B⟩
  classes : Nat.card (Partners.Fibre A) = 2
  ordered_left : AllRealized A
  ordered_right : AllRealized B

theorem classification (ha : PrimitiveGraph A) (hb : PrimitiveGraph B)
    (s : Sparse A) (t : SG.Tail A 2) (w : IsUnit (ints A))
    (p : ∀ x : group A b, charge x=0)
    (e : X=ints U) (l : X*Y=ints A) (r : Y*X=ints B)
    (q : Y*ints A^6=ints V) (v : Second.evaluate X Y= -3) : Classified A B := by
  have f := flat_of_charge w s p
  have a := delayed_lag e l r q
  let x : Rep A B := ⟨U,V,7,0,a⟩
  have h : SG.Tail B 2 := by
    intro d _ hd
    rw [← Streams.equal_count a d]
    exact t d hd
  have z : (SG.rule 2).cost X Y ≠ 0 := by
    intro u
    have j := s.detect l r
    rw [u,map_zero,v] at j
    exact (by decide : (0:Bit) ≠ ((-3:ℤ):Bit)) j
  refine ⟨ha,hb,⟨U,V,a⟩,⟨7,by decide,U,V,a.left,a.right.symm,a.first,a.last⟩,
    f.separates s x (word_of_letter e l r) z,?_,f.realized ha t,(f.transport x).realized hb h⟩
  rw [Saturation.index ha t,f.stabilizer s,AddSubgroup.index_bot,Layers.vectors_card]
  rfl


end WilliamsSSE.Paper.Central
end

