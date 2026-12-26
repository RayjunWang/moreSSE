import Paper.SmallRoots

/-! # The displayed words give opposite nonzero third-period labels -/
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

def labelTwo := SG.rotation 2 2 1
def labelThree := SG.rotation 3 3 1

theorem encode_two (h : 0 < 2) :
    (Layers.encode h labelTwo).val = top (tau 2) (tau 2) := by
  unfold labelTwo
  rw [Layers.encode_rotation h 1 1,rot_top 1 (by decide)]
  change generator 1 ^ 1 = _
  rw [pow_one,generator,pow_one]

theorem encode_three (h : 0 < 3) :
    (Layers.encode h labelThree).val = top (tau 3 ^ 2) (tau 3) := by
  unfold labelThree
  rw [Layers.encode_rotation h 2 1,rot_top 2 (by decide)]
  change generator 2 ^ 1 = _
  rw [pow_one,generator]

theorem odd_label : Tagged (twoRows ninth) labelTwo := by
  have u := ((((((east_lift twist 3).mul (south_lift X 3)).mul (east_lift (-X) 3)).mul
    (south_lift (-twist) 3)).mul (east_lift 1 3)).mul (south_lift (-(X^2)) 3)).mul
      (east_lift (-1) 3)
  rw [← oddWord,nine_product] at u
  refine ⟨by decide,_,u,low_table (by decide +kernel),?_⟩
  simp only [map_mul,push_root,downgrade_reduce]
  simp only [twist,map_sub,map_neg,map_pow,map_one,
    show reduce 2 X = tau 2 from rfl,tau_nil,sub_zero,neg_zero,
    rzero (by decide : 1 ≠ 0),rneg (by decide : 0 ≠ 1),rneg (by decide : 1 ≠ 0),
    encode_two,top,opp,bracket]
  group

theorem plus_label : Tagged (twoRows tenth) labelThree := by
  have u := (((((east_lift X 4).mul (south_lift (X^2) 4)).mul (east_lift (X^2-X) 4)).mul
    (south_lift (-X) 4)).mul (east_lift (-(X^2)) 4)).mul (south_lift twist 4)
  rw [← plusWord,ten_product] at u
  refine ⟨by decide,_,u,low_table (by decide +kernel),?_⟩
  simp only [map_mul,push_root,downgrade_reduce,twist,map_sub,map_neg,map_pow,encode_three]
  exact six_value (tau 3) (tau_nil 3)

theorem minus_label : Tagged (twoRows other) (-labelThree) := ten_inverse ▸ plus_label.adj

end WilliamsSSE.Paper.SmallGraphs
end

