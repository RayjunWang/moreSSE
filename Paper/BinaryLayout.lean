import Paper.Layout

/-!
# Wiring the input and view serializers to the polynomial-size circuits
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Codec Binding Enrollment
open scoped Classical

def finBits (w : ℕ → ℕ) : Ports (fun n => Field (w n)) :=
  via (num w) (fun _ => Fin.val)
def keyBits (p : ℕ → Params) : Ports (fun n => Seed (p n)) :=
  let v := arr (fun n => Fin (p n).d) (finBits (fun n => (p n).lam))
  let t := arr (fun n => Fin (p n).lam) (finBits (fun n => (p n).g))
  pair v (pair v (pair (arr (fun n => Fin (p n).d) v) (pair t t)))

def matrixBits (p : ℕ → Params) : Ports (fun n => BMat (p n)) :=
  arr (fun n => Fin (p n).d) (arr (fun n => Fin (p n).d) (finBits (fun n => (p n).b)))

def pairBits (p : ℕ → Params) := pair (matrixBits p) (matrixBits p)

theorem digit (k : ℕ) (x : Field k) (i : Fin k) :
    bit (field k x i) = x.val.testBit i.val := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rfl

theorem binary {X : Type} (k : ℕ) (v : X → ℕ) (e : X ≃ Vec k)
    (he : ∀ x i, bit (e x i) = (v x).testBit i.val) :
    Layout (read v (num (fun _ => k) 0)) e := by
  let g (j : Fin (k+1)) := fun x => (BitVec.ofNat k (v x)).getLsbD j.val
  have hg (j : Fin (k+1)) : g j ∈ read v (num (fun _ => k) 0) :=
    ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
  constructor
  · intro i
    have hi : (fun x => bit (e x i)) = g i.castSucc := by
      funext x
      rw [he]
      simp [g,BitVec.getLsbD_ofNat,i.isLt]
    rw [hi]
    exact hg _
  · rintro _ ⟨_,⟨_,⟨j,rfl⟩,rfl⟩,rfl⟩
    by_cases h : j.val < k
    · refine .inr ⟨⟨j.val,h⟩,funext fun x => ?_⟩
      change (BitVec.ofNat k (v x)).getLsbD j.val = bit (e x _)
      rw [he,BitVec.getLsbD_ofNat]
      simp only [h,decide_true,Bool.true_and]
    · exact .inl ⟨false,funext fun x =>
        (BitVec.getLsbD_of_ge (BitVec.ofNat k (v x)) _ (le_of_not_gt h)).symm⟩

theorem field_layout (k : ℕ) :
    Layout (finBits (fun _ => k) 0) (field k) :=
  binary k Fin.val _ (digit k)

theorem residue_layout (k : ℕ) :
    Layout (rz (fun _ => k) 0) (residue k) :=
  binary k ZMod.val _ (fun x i => digit k (repr k x) i)

theorem key_layout (p : ℕ → Params) (n : ℕ) :
    Layout (keyBits p n) (seed (p n)) := by
  let v := (field_layout (p n).lam).vector (Equiv.refl (Fin (p n).d))
  let a := (field_layout (p n).g).vector (Equiv.refl (Fin (p n).lam))
  exact (v.prod (v.prod ((v.vector (Equiv.refl (Fin (p n).d))).prod (a.prod a)))).cast
    (by unfold Params.m; ring)

theorem endpoints_layout (p : ℕ → Params) (n : ℕ) :
    Layout (pairBits p n) (endpoints (p n)) := by
  let m := ((field_layout (p n).b).vector (Equiv.refl (Fin (p n).d))).vector
    (Equiv.refl (Fin (p n).d))
  exact (m.prod m).cast (by unfold Params.endpointBits; ring)

theorem view_layout (p : ℕ → Params) (n : ℕ) :
    Layout (view p n) (Codec.view (p n)) := by
  let r := residue_layout (p n).w
  exact ((r.vector (Codec.index (p n))).prod (r.vector (gates (p n)))).cast
    (by unfold Params.viewBits; ring)

theorem narrow_finBits {w : ℕ → ℕ} (hw : Poly w) : Narrow (finBits w) :=
  (narrow_num hw).pull _

theorem Scale.narrow_key {p : ℕ → Params} (hp : Scale p) : Narrow (keyBits p) := by
  have v := (narrow_finBits hp.lam).arr (poly_fin hp.d)
  have t := (narrow_finBits hp.g).arr (poly_fin hp.lam)
  exact v.duo (v.duo ((v.arr (poly_fin hp.d)).duo (t.duo t)))

end SSEID.Circuit
end
