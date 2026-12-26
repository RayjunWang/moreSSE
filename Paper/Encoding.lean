import Paper.Enrollment
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Fixed-width serialization

The equivalences below fix the order, including the row-major convention
and the order of the four kinds of gates. They need no arbitrary enumeration.
-/
set_option autoImplicit false
namespace SSEID.Codec

open Enrollment Binding

variable {A B : Type} {a b c : ℕ}

def castWidth (e : A ≃ Vec a) (h : a = b) : A ≃ Vec b :=
  e.trans (Equiv.arrowCongr (finCongr h) (Equiv.refl _))

def join (x : A ≃ Vec a) (y : B ≃ Vec b) : (A × B) ≃ Vec (a+b) :=
  (x.prodCongr y).trans (((Equiv.sumArrowEquivProdArrow (Fin a) (Fin b)
    (ZMod 2)).symm).trans (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)))

def block (idx : A ≃ Fin a) (e : B ≃ Vec b) : (A → B) ≃ Vec (a*b) :=
  (Equiv.arrowCongr idx e).trans ((Equiv.curry (Fin a) (Fin b) (ZMod 2)).symm.trans
    (Equiv.arrowCongr finProdFinEquiv (Equiv.refl _)))

def fields (a : ℕ) (e : B ≃ Vec b) : (Fin a → B) ≃ Vec (a*b) :=
  block (Equiv.refl _) e

def field (b : ℕ) : Field b ≃ Vec b :=
  finFunctionFinEquiv.symm.trans
    (Equiv.arrowCongr (Equiv.refl _) (ZMod.finEquiv 2).toEquiv)

theorem field_value (z : Field b) :
    z.val = ∑ j : Fin b, (field b z j).val * 2 ^ j.val := by
  have h := (finFunctionFinEquiv (m:=2) (n:=b)).apply_symm_apply z
  exact congrArg Fin.val h.symm

def repr (b : ℕ) : ZMod (2^b) ≃ Field b where
  toFun x := ⟨x.val, x.val_lt⟩
  invFun z := (z.val : ZMod (2^b))
  left_inv x := ZMod.natCast_zmod_val x
  right_inv z := Fin.ext (ZMod.val_natCast_of_lt z.isLt)

def residue (b : ℕ) : ZMod (2^b) ≃ Vec b := (repr b).trans (field b)

def seed (p : Params) : Seed p ≃ Vec p.m :=
  let v := fields p.d (field p.lam)
  let err := fields p.d v
  let run := fields p.lam (field p.g)
  castWidth (join v (join v (join err (join run run)))) (by unfold Params.m; ring)

def fromCoins (p : Params) (x : Vec p.m) := keygen p ((seed p).symm x)

theorem fromCoins_correct (p : Params) (x : Vec p.m) :
    let o := fromCoins p x
    wellFormed p.b o.1.1 ∧ wellFormed p.b o.1.2 ∧ Chain p.b o.1.1 o.1.2 o.2 :=
  keygen_correct p _

abbrev BMat (p : Params) := Fin p.d → Fin p.d → Field p.b

def endpoints (p : Params) : BMat p × BMat p ≃ Vec p.endpointBits :=
  let sq := fields p.d (fields p.d (field p.b))
  castWidth (join sq sq) (by unfold Params.endpointBits; ring)

def ixProd (x : A ≃ Fin a) (y : B ≃ Fin b) : A × B ≃ Fin (a*b) :=
  (x.prodCongr y).trans finProdFinEquiv

def ixSum (x : A ≃ Fin a) (y : B ≃ Fin b) : A ⊕ B ≃ Fin (a+b) :=
  (x.sumCongr y).trans finSumFinEquiv

def index (p : Params) : Idx p.d p.b p.h ≃ Fin p.n :=
  let i := Equiv.refl (Fin p.d)
  let side := finTwoEquiv.symm
  (ixProd (Equiv.refl (Fin (p.h+1))) (ixProd side (ixProd i (ixProd i
    (Equiv.refl (Fin p.b)))))).trans (finCongr (by rw [Params.h_succ, Params.n]; ring))

theorem side_order : finTwoEquiv.symm false = 0 ∧ finTwoEquiv.symm true = 1 := by decide

abbrev Cell (d : ℕ) := Fin d × Fin d

def gateParts (d b h : ℕ) :
    Gate d b h ≃ Idx d b h ⊕ Cell d ⊕ (Fin h × Cell d) ⊕ Cell d where
  toFun
    | .bit i => .inl i
    | .start i j => .inr (.inl (i,j))
    | .mid a i j => .inr (.inr (.inl (a,i,j)))
    | .stop i j => .inr (.inr (.inr (i,j)))
  invFun
    | .inl i => .bit i
    | .inr (.inl (i,j)) => .start i j
    | .inr (.inr (.inl (a,i,j))) => .mid a i j
    | .inr (.inr (.inr (i,j))) => .stop i j
  left_inv g := by cases g <;> rfl
  right_inv a := by rcases a with _|(_|(_|_)) <;> rfl

def gates (p : Params) : Gate p.d p.b p.h ≃ Fin p.q :=
  let m := ixProd (Equiv.refl (Fin p.d)) (Equiv.refl (Fin p.d))
  (gateParts _ _ _).trans
    ((ixSum (index p) (ixSum m (ixSum (ixProd (Equiv.refl (Fin p.h)) m) m))).trans
      (finCongr (by rw [Params.q, ← p.h_succ]; ring)))

abbrev Share (p : Params) := Data p.d p.b p.h p.w
abbrev Mask (p : Params) := Gate p.d p.b p.h → ZMod (2 ^ p.w)
abbrev View (p : Params) := Share p × Mask p

def view (p : Params) : View p ≃ Vec p.viewBits :=
  castWidth (join (block (index p) (residue p.w)) (block (gates p) (residue p.w)))
    (by unfold Params.viewBits; ring)

theorem view_bits (p : Params) : Nat.card (View p) = 2 ^ p.viewBits := by
  rw [Nat.card_congr (view p), Nat.card_eq_fintype_card, Binding.vec_card]

end SSEID.Codec
