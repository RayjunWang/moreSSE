import Paper.CoefficientAugment

/-! # Transport on stable K₂ to the polynomial presentation -/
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
open Polynomial

def relativeSeries (h : 0 < N) (q : ℕ) : Subgroup (St (Series N q)) :=
  project.ker ⊓ (push (augBar h q)).ker

instance (h : 0 < N) (q : ℕ) : CommGroup (relativeSeries h q) where
  __ := (inferInstance : Group (relativeSeries h q))
  mul_comm x y := Subtype.ext ((kernel_central x.property.1 y.val).eq)

theorem push_from (h : 0 < N) (q : ℕ) (z : St (ModRing N q)) :
    push (fromSeries h q) (push (toSeries N q) z) = z := by
  have e : (fromSeries h q).comp (toSeries N q) = RingHom.id _ :=
    RingHom.ext (fun x => (seriesEquiv h q).symm_apply_apply x)
  rw [pushed,e,push_id,MonoidHom.id_apply]

theorem push_to (h : 0 < N) (q : ℕ) (z : St (Series N q)) :
    push (toSeries N q) (push (fromSeries h q) z) = z := by
  have e : (toSeries N q).comp (fromSeries h q) = RingHom.id _ :=
    RingHom.ext (fun x => (seriesEquiv h q).apply_symm_apply x)
  rw [pushed,e,push_id,MonoidHom.id_apply]

def transport (h : 0 < N) (q : ℕ) : target h q ≃* relativeSeries h q where
  toFun x := ⟨push (toSeries N q) x.val,by
    have a := (relative_mod_iff h x.val).mp x.property
    refine ⟨kernel_any _ a.1,?_⟩
    change push ((augMod h q).comp (fromSeries h q)) (push (toSeries N q) x.val)=1
    rw [← pushed,push_from,a.2]⟩
  invFun y := ⟨push (fromSeries h q) y.val,(relative_mod_iff h _).mpr
    ⟨kernel_any _ y.property.1,by rw [pushed];exact y.property.2⟩⟩
  left_inv x := Subtype.ext (push_from h q _)
  right_inv y := Subtype.ext (push_to h q _)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

def coordinateIso (h : 0 < N) (a : 0 < q) : Additive (relativeSeries h q) ≃+ Product N q :=
  ((transport h q).symm.toAdditive).trans (iso h a)

def reduction (h : 0 < N) (q : ℕ) : SG.Vector N →+ Additive (relativeSeries h q) :=
  ((transport h q).toAdditive.toAddMonoidHom).comp (reduceH h q)

theorem action (h : 0 < N) (q : ℕ) (v : SG.Vector N) :
    (reduction h q v).toMul.val =
      push ((toSeries N q).comp (modOut N q)) (encode h (-v)).val := pushed .. 

theorem quotient (h : 0 < N) (a : 0 < q) (v : SG.Vector N) :
    coordinateIso h a (reduction h q v) = pi N q v := by
  change iso h a ((transport h q).toAdditive.symm
    ((transport h q).toAdditive (reduceH h q v)))=_
  rw [AddEquiv.symm_apply_apply,formula]

theorem bijective (h : 0 < N) (a : 0 < q) :
    Function.Bijective (reduction h q) ↔ common N ∣ q := by
  rw [← exact_isomorphism h a]
  exact Function.Bijective.of_comp_iff' (transport h q).toAdditive.bijective (reduceH h q)

end WilliamsSSE.Paper.Coefficients
end
