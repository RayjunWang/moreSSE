import Paper.LowSecond

/-! # Permuting and separating triples of independent labels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
variable [Fintype A] [Fintype B]

def tri (f : A → A → A → ℤ) := ∑ x, ∑ y, ∑ z, f x y z

theorem tri_eq {f g : A → A → A → ℤ} (e : ∀ x y z, f x y z=g x y z) :
    tri f=tri g := congrArg tri (funext fun _ => funext fun _ => funext fun _ => e _ _ _)

theorem tri_plus (f g : A → A → A → ℤ) :
    tri (fun x y z => f x y z + g x y z) = tri f + tri g := by
  simp only [tri,sum_add_distrib]

theorem tri_minus (f g : A → A → A → ℤ) :
    tri (fun x y z => f x y z - g x y z) = tri f - tri g := by
  simp only [tri,sum_sub_distrib]

theorem tri_xy (f : A → A → A → ℤ) :
    tri (fun x y z => f y x z) = tri f := sum_comm

theorem tri_yz (f : A → A → A → ℤ) :
    tri (fun x y z => f x z y) = tri f :=
  sum_congr rfl fun _ _ => sum_comm

theorem tri_zxy (f : A → A → A → ℤ) :
    tri (fun x y z => f z x y) = tri f := by
  rw [tri_yz (fun x y z => f y x z),tri_xy]

theorem tri_yzx (f : A → A → A → ℤ) :
    tri (fun x y z => f y z x) = tri f := by
  rw [tri_xy (fun x y z => f x z y),tri_yz]

theorem tri_zyx (f : A → A → A → ℤ) :
    tri (fun x y z => f z y x) = tri f := by
  rw [tri_xy (fun x y z => f z x y),tri_zxy]

def combine (f : A → A → A → ℤ) (g : B → B → B → ℤ) (x y z : A × B) :=
  f x.1 y.1 z.1 * g x.2 y.2 z.2

theorem tri_pair (f : A → A → A → ℤ) (g : B → B → B → ℤ) :
    tri (combine f g) = tri f * tri g := by
  simp only [tri,combine,Fintype.sum_prod_type,sum_mul]
  simp only [mul_sum]
  apply sum_congr rfl; intro x _
  conv_lhs => rw [sum_comm]
  apply sum_congr rfl; intro y _
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl; intro x' _
  exact sum_comm

end WilliamsSSE.Paper.LowPeriods
end
