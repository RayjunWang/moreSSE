import Paper.Encoding

/-!
# Exact witness representation for Section 22.4

The public endpoints may be arbitrary well-formatted matrices, including
ones with zero entries. All width obligations are derived from the parameter.
-/
set_option autoImplicit false

namespace SSEID.Protocol

open Codec Enrollment

abbrev Public (p : Params) := Mat p.d × Mat p.d

def format (p : Params) (P : Public p) : Prop :=
  (∀ i j, P.1 i j < 2 ^ p.b) ∧ (∀ i j, P.2 i j < 2 ^ p.b)

def statement (p : Params) (P : Public p) (z : Factors p.d p.h) : Prop :=
  format p P ∧ Chain p.b P.1 P.2 z

def F (p : Params) (P : Public p) (x : Share p) : Mask p :=
  fun g => residual P.1 P.2 g x

theorem quadratic (p : Params) (P : Public p) : Quad (F p P) := by
  intro x y z
  exact funext (fun g => residual_quad P.1 P.2 g x y z)

theorem zeros (p : Params) (P : Public p) (hp : format p P) (x : Share p) :
    F p P x = 0 ↔ (∀ i, x i = 0 ∨ x i = 1) ∧ Chain p.b P.1 P.2 (readFactors x) := by
  have hw : 2 ^ p.b ≤ 2 ^ p.w := Nat.pow_le_pow_right (by decide) p.b_le_w
  rw [funext_iff]
  exact residual_iff p.d_pos p.w_pos p.capacity _ _
    (fun i j => (hp.1 i j).trans_le hw) (fun i j => (hp.2 i j).trans_le hw) x

def encode (p : Params) (z : Factors p.d p.h) (hb : ∀ m s i j, z m s i j < 2^p.b) :
    Share p :=
  fun a => ((field p.b ⟨z a.1 a.2.1 a.2.2.1 a.2.2.2.1,
    hb a.1 a.2.1 a.2.2.1 a.2.2.2.1⟩ a.2.2.2.2).val : ZMod (2^p.w))

variable {p : Params} {P : Public p} {z : Factors p.d p.h}

theorem encode_bits (hb : ∀ m s i j, z m s i j < 2^p.b) (a : Idx p.d p.b p.h) :
    encode p z hb a = 0 ∨ encode p z hb a = 1 := by
  unfold encode
  generalize field p.b _ _ = v
  have h := v.val_lt
  rcases (show v.val = 0 ∨ v.val = 1 by omega) with he|he
  · left; rw [he,Nat.cast_zero]
  · right; rw [he,Nat.cast_one]

theorem read_encode (hb : ∀ m s i j, z m s i j < 2^p.b) :
    readFactors (encode p z hb) = z := by
  funext m s i j
  let v : Field p.b := ⟨z m s i j,hb m s i j⟩
  calc
    _ = ∑ k, (field p.b v k).val * 2 ^ k.val := by
      unfold readFactors decode
      apply Finset.sum_congr rfl
      intro k _
      have ht : 2 ≤ 2 ^ p.w := by
        simpa using Nat.pow_le_pow_right (by decide : 0 < 2) p.w_pos
      have hv : (field p.b v k).val < 2 ^ p.w := (field p.b v k).val_lt.trans_le ht
      change 2 ^ k.val * ((↑(field p.b v k).val : ZMod (2^p.w))).val = _
      rw [ZMod.val_natCast_of_lt hv, mul_comm]
    _ = _ := (field_value v).symm

theorem encode_zero (h : statement p P z) : F p P (encode p z h.2.1) = 0 :=
  (zeros p P h.1 _).mpr ⟨encode_bits h.2.1, by rw [read_encode]; exact h.2⟩

theorem read_injective {x y : Share p} (hx : ∀ i, x i = 0 ∨ x i = 1)
    (hy : ∀ i, y i = 0 ∨ y i = 1) (h : readFactors x = readFactors y) : x = y := by
  funext a
  rcases a with ⟨m,s,i,j,k⟩
  let bits (u : Share p) (hu : ∀ i, u i = 0 ∨ u i = 1) (l : Fin p.b) : Fin 2 :=
    ⟨(u (m,s,i,j,l)).val, by
      rcases hu (m,s,i,j,l) with h0|h1
      · rw [h0,ZMod.val_zero]; decide
      · rw [h1,ZMod.val_one_eq_one_mod]
        exact (Nat.mod_le _ _).trans_lt (by decide)⟩
  have eq (u : Share p) (hu : ∀ i, u i = 0 ∨ u i = 1) :
      (finFunctionFinEquiv (bits u hu)).val = readFactors u m s i j := by
    rw [finFunctionFinEquiv_apply]
    exact Finset.sum_congr rfl (fun _ _ => Nat.mul_comm _ _)
  have hh : finFunctionFinEquiv (bits x hx) = finFunctionFinEquiv (bits y hy) := by
    apply Fin.ext
    rw [eq x hx, eq y hy, h]
  exact ZMod.val_injective _ (congrArg Fin.val (congrFun (finFunctionFinEquiv.injective hh) k))

/-- The zeros and the accepted witnesses are in one-to-one correspondence. -/
def zeroEquiv (p : Params) (P : Public p) (hp : format p P) :
    {x : Share p // F p P x = 0} ≃ {z // Chain p.b P.1 P.2 (h:=p.h) z} where
  toFun x := ⟨readFactors x.val, ((zeros p P hp _).mp x.property).2⟩
  invFun z := ⟨encode p z.val z.property.1, encode_zero ⟨hp,z.property⟩⟩
  left_inv x := by
    have hw := (zeros p P hp _).mp x.property
    exact Subtype.ext (read_injective (p:=p) (encode_bits hw.2.1) hw.1 (read_encode hw.2.1))
  right_inv z := Subtype.ext (read_encode z.property.1)

theorem witness_iff (p : Params) (P : Public p) (hp : format p P) :
    (∃ x : Share p, F p P x = 0) ↔ ∃ z, statement p P z := by
  constructor
  · rintro ⟨x,hx⟩
    exact ⟨_,hp,((zeros p P hp _).mp hx).2⟩
  · rintro ⟨z,hz⟩
    exact ⟨_,encode_zero hz⟩

theorem key_statement (p : Params) (r : Seed p) :
    statement p (first p r,last p r) (witness p r) := by
  obtain ⟨ha,hb,hc⟩ := keygen_correct p r
  exact ⟨⟨fun i j => (ha i j).2, fun i j => (hb i j).2⟩,hc⟩

end SSEID.Protocol
