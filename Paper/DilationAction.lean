import Paper.DilationRead
import Paper.DilationAway

/-! # The induced additive endomorphism in cyclic coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
variable {M : Type} [AddCommGroup M] [Module Z M] {g : Fin m → M} {x : M}
  {f : Fin 2 → M}
open Williams.Restriction Williams.Restriction.Stable Williams.Congruence
open Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Rotation (ids F L D)

open Layers (encode encode_bijective encode_zero encode_add)
def decodeCost (hn : 0 < N) := (Equiv.ofBijective _ (encode_bijective hn)).symm

theorem decode_spec (hn : 0 < N) (x : Layers.relativeGroup N hn) :
    encode hn (decodeCost hn x) = x :=
  (Equiv.ofBijective _ (encode_bijective hn)).apply_symm_apply _

def action (hn : 0 < N) (c : ℕ) : SG.Vector N →+ SG.Vector N where
  toFun v := decodeCost hn (sigma hn c (encode hn v))
  map_zero' := by
    apply (encode_bijective hn).1
    rw [decode_spec,encode_zero,map_one]
  map_add' a b := by
    apply (encode_bijective hn).1
    rw [decode_spec,encode_add,encode_add,decode_spec,decode_spec,map_mul]

theorem action_spec (hn : 0 < N) (c : ℕ) (v : SG.Vector N) :
    (encode hn (action hn c v)).val = push (scale c N) (encode hn v).val :=
  congrArg Subtype.val (decode_spec hn (sigma hn c (encode hn v)))

theorem compose (hn : 0 < N) (c m : ℕ) (v : SG.Vector N) :
    action hn m (action hn c v) = action hn (m*c) v := by
  apply (encode_bijective hn).1
  apply Subtype.ext
  rw [action_spec,action_spec,action_spec,← MonoidHom.comp_apply,push_comp,scale_mul]

def generator (N m : ℕ) [NeZero m] : SG.Vector N := SG.rotation N m 1

theorem on_generator (hn : 0 < N) (c : ℕ) (r : 1 < m) :
    action hn c (generator N m) = (SG.plan N).price (motion c m) := by
  obtain _|j := m
  · omega
  have e : (1:Fin (j+1)).val = 1 := Nat.mod_eq_of_lt r
  apply (encode_bijective hn).1
  apply Subtype.ext
  rw [action_spec,generator,Layers.encode_rotation,e,pow_one,price_scale c (by omega)]

theorem decompose (v : SG.Vector N) :
    v = ∑ i : Fin N, (v i).val • generator N (i.val+1) := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp [generator,SG.rotation,SG.transfer]
  · intro i _ ne
    have h : i.val ≠ j.val := fun e => ne (Fin.ext e)
    simp [generator,SG.rotation,h]
  simp

theorem killed (m N : ℕ) [NeZero m] : m • generator N m = 0 := by
  rw [generator,← map_nsmul,nsmul_one,Fin.natCast_self,map_zero]

end WilliamsSSE.Paper.Dilation
end
