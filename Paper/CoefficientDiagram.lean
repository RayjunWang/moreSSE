import Paper.CoefficientTarget

/-! # Isomorphism induced by two surjections with the same kernel -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Coefficients
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
variable {R S T G J : Type} [CommRing R] [CommRing S] [CommRing T] [Group G] [Group J]
variable {t η a b : R} {i j k l p : ℕ} {α : ℕ × ℕ} {m : ℤ}
variable {f : R →+* S} {g : St R →* G} {u v z : St R}
open Layers
variable {N M D q d n j r s : ℕ} {h : 0 < N}
variable {i k : ℕ} {x : RingAt N}
open Residues
variable {v w : SG.Vector N}
open scoped Fin.CommRing Fin.NatCast

abbrev Product (N q : ℕ) := (i : Fin N) → ZMod ((dropPrimes q).gcd (i.val+1))

def pi (N q : ℕ) : SG.Vector N →+ Product N q :=
  AddMonoidHom.pi (fun i => (ZMod.castHom (Nat.gcd_dvd_right (dropPrimes q) (i.val+1))
    (ZMod _)).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i))

theorem onto_pi (N q : ℕ) : Function.Surjective (pi N q) := by
  intro v
  choose w e using fun i =>
    ZMod.castHom_surjective (Nat.gcd_dvd_right (dropPrimes q) (i.val+1)) (v i)
  exact ⟨w,funext e⟩

theorem pi_zero (v : SG.Vector N) :
    pi N q v = 0 ↔ ∀ i, (dropPrimes q).gcd (i.val+1) ∣ (v i).val := by
  rw [funext_iff]
  apply forall_congr'
  intro i
  change ZMod.castHom (Nat.gcd_dvd_right (dropPrimes q) (i.val+1)) (ZMod ((dropPrimes q).gcd (i.val+1))) (v i) = 0 ↔ _
  have e : (v i : ZMod (i.val+1)) = ((v i).val : ZMod (i.val+1)) := (Fin.cast_val_eq_self _).symm
  nth_rw 1 [e]
  rw [map_natCast,ZMod.natCast_eq_zero_iff]

theorem fiber (h : 0 < N) (a : 0 < q) (x y : SG.Vector N) :
    reduceH h q x=reduceH h q y ↔ pi N q x=pi N q y := by
  rw [← sub_eq_zero,← map_sub,test_zero,criterion h a,← pi_zero, map_sub,sub_eq_zero]

variable {A B C : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]

def diagram (F : A →+ B) (G : A →+ C) (s : Function.Surjective F)
    (t : Function.Surjective G) (e : ∀ x y, F x=F y ↔ G x=G y) : B ≃+ C :=
  let a := Function.surjInv s
  let b := Function.surjInv t
  have ha : ∀ x, F (a x)=x := Function.surjInv_eq s
  have hb : ∀ y, G (b y)=y := Function.surjInv_eq t
  { toFun := fun x => G (a x)
    invFun := fun y => F (b y)
    left_inv := fun x => ((e ..).mpr (hb (G (a x)))).trans (ha x)
    right_inv := fun y => ((e ..).mp (ha (F (b y)))).trans (hb y)
    map_add' := fun x y => by
      rw [← map_add]
      exact (e ..).mp (by rw [ha,map_add,ha,ha]) }

theorem diagram_eq (F : A →+ B) (G : A →+ C) (s : Function.Surjective F)
    (t : Function.Surjective G) (e : ∀ x y, F x=F y ↔ G x=G y) (x : A) :
    diagram F G s t e (F x)=G x := (e ..).mp (Function.surjInv_eq s _)

end WilliamsSSE.Paper.Coefficients
end
