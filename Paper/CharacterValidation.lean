import Paper.CharacterData

/-!
# Checking the four signed lag identities on raw data
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

theorem castPower {n k : α → ℕ} {A : Family n n} (hn : Primrec n)
    (ha : Effective A) (hk : Primrec k) :
    ZEffective (m := n) (n := n) (fun x => ints (A x) ^ k x) := by
  simp only [← ints_pow]
  exact ZEffective.nat (Effective.pow hn ha hk)

theorem valid_prim : PrimrecPred Valid := by
  have p := ZEffective.nat src_eff
  have q := ZEffective.nat dst_eff
  have f := ZEffective.eq rows_prim cols_prim (p.mul rows_prim left_eff)
    (left_eff.mul cols_prim q)
  have r := ZEffective.eq cols_prim rows_prim (q.mul cols_prim right_eff)
    (right_eff.mul rows_prim p)
  have a := ZEffective.eq rows_prim rows_prim (left_eff.mul cols_prim right_eff)
    (castPower rows_prim src_eff lag_prim)
  have b := ZEffective.eq cols_prim cols_prim (right_eff.mul rows_prim left_eff)
    (castPower cols_prim dst_eff lag_prim)
  refine (f.and (r.and (a.and b))).of_eq (fun x => ?_)
  exact ⟨fun ⟨h,i,j,k⟩ => ⟨h,i,j,k⟩, fun h => ⟨h.forward,h.reverse,h.first,h.second⟩⟩

end WilliamsSSE.Paper.CharacterAlgorithm
end
