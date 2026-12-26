import Paper.ForbiddenRegular

/-! # The graph tests with the exact endpoint precision -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forbidden
open Williams Williams.Rounding Williams.Crossing
variable {k m n j : ℕ} {a h y : ℝ}
open Polynomial
local notation "S" => Rounding.S
local notation "P" => Polynomial ℝ
variable {p q u : Polynomial ℝ} {f g : Rounding.S}
open Matrix
local notation "I" => Fin 3
local notation "M" => Matrix I I S
local notation "PM" => Matrix I I P
local notation "G" => (Matrix I I S)ˣ
local notation "W" => I → S
local notation "V" => I → ℝ
local notation "N" => (2*k)

namespace Side
variable (s : Side k)

theorem test (g : Data k) :
    TestGraph r R 1 (topError b θ) (lowMargin b θ) b N (32*N) (z:S) 1 1 (geom 2 (32*N))
      (0:W) s.D s.L (O k) s.T := by
  refine ⟨s.valid g,?_,?_,s.vanishing,s.ratios,?_,s.small_product,
    s.remainder g,fun i j n hn lt => s.segment g i j _ n hn lt,s.large_product g⟩
  · intro i
    exact (delay (s.x i) (3*N)).mono (by omega)
  · exact fun _ => delay β N
  · rw [O_val]
    exact fun _ => btp

theorem low_list (g : Data k) : LowList R (rho b) N (0:W) := by
  have hk := g.pos
  refine ⟨fun _ => ⟨0,by simp,by simp; omega,?_⟩,by simp,by simp⟩
  rw [weight,Polynomial.coe_zero,norm_zero]
  norm_num [rho,b]

theorem basic_root : RootTest r R (1 - (z:S)) 1 1 := by
  refine ⟨?_,⟨?_⟩⟩
  · rw [← one_minus,d,Polynomial.coe_sub,Polynomial.coe_one,mul_one]
  · rw [mul_one,sub_self,weight,Polynomial.coe_zero,norm_zero]
    norm_num

end Side

end WilliamsSSE.Paper.Forbidden
end
