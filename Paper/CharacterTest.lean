import Paper.CharacterTestInput

/-!
# Primitive recursion for the subgroup of periodic permutations
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm.Membership
open Primrec Machine Williams.PositiveDelay

theorem data : Data view matrix (fun x => x.1.2.sum) := by
  have a : Short view order :=
    Short.index.mono fun x => by
      change EdgeCoordinate.m (attach x) ≤ EdgeCoordinate.size (attach x)
      unfold EdgeCoordinate.size
      omega
  have b : Short view (fun x => x.1.2.sum) :=
    Short.index.mono fun x => by
      change EdgeCoordinate.n (attach x) ≤ EdgeCoordinate.size (attach x)
      unfold EdgeCoordinate.size
      omega
  refine ⟨order_can,a,EdgeCoordinate.cols.pull query,b,?_,?_⟩
  · intro Y Δ v i j hi hj
    have addr := (hi.can.mul (order_can.pull v)).add hj.can
    exact Machine.Signed.natural (EdgeCoordinate.get (query.comp v) 0 addr).read
  · intro x i j
    have h := EdgeCoordinate.total (xs := x.1.2) (fun n => n) 0 rfl
      (i.val * order x + j.val)
    have d : matrix x i j ≤ x.1.2.sum := by
      change x.1.2.getD (i.val * order x + j.val) 0 ≤ x.1.2.sum
      simpa using h
    exact d.trans Nat.lt_two_pow_self.le

theorem colors : Colors view (fun x => unpack (cutoff x) x.2.2) := by
  intro Y Δ v i hi
  exact (EdgeCoordinate.get (query.comp v) 2 hi.can).mod (hi.can.add (Can.lit 1))

def InGroup (x : Input) := unpack (cutoff x) x.2.2 ∈ SG.group (matrix x) (cutoff x)

theorem bit_prim : Primrec (fun x => Machine.bit (InGroup x)) :=
  extract (data.member period_can period_short colors)

theorem primitive : PrimrecPred InGroup := by
  have p := bit_prim
  refine (Primrec.eq.comp p (Primrec.const 1)).of_eq ?_
  intro x
  by_cases e : InGroup x <;> simp [Machine.bit,e]

end WilliamsSSE.Paper.CharacterAlgorithm.Membership
end
