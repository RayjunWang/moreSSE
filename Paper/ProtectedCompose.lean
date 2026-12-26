import Paper.ProtectedCycle

/-! # A family of admissible periodic sequences with independently readable slots -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

theorem assemble (c : Binary A p) (hp : 0<p)
    (s : Segment A r c.base c.base z) (hr : 0 < r) (b : ℕ) :
    Nonempty (Coding A p b (b*p+r)) := by
  choose g legal read tail using fun v : Bits b => concat c s v
  choose f ok cyc pref using fun v => close (by omega : 0 < b*p+r) (legal v)
  refine ⟨f,ok,cyc,?_,?_⟩
  · intro x y a
    funext i
    apply c.sep
    intro j t
    have h := cut_lt i t
    have q := a _ h
    rw [pref x _ (by omega),pref y _ (by omega),read _ _ _ t,read _ _ _ t] at q
    exact q
  intro x y a k e i h g'
  rw [pref x _ h,pref y _ h]
  by_cases l : i < b*p
  · obtain ⟨u,j,t,rfl,d⟩ := locate hp l g'
    rw [read _ _ _ t,read _ _ _ t,e u d]
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt l)
  rw [tail,tail]

theorem code [Nonempty (Fin m)] (a : Growth.Double A p) (hp : 0 < p)
    (h : b*p+p ≤ d) : Nonempty (Coding A p b d) := by
  obtain ⟨c⟩ := choices a hp
  obtain ⟨r,e⟩ := Nat.exists_eq_add_of_le (show b*p ≤ d by omega)
  have l := Growth.later a hp (t:=r) (by omega) c.base c.base
  obtain ⟨z,f⟩ := segment_of_power (show (A^r) c.base c.base ≠ 0 by omega)
  rw [e]
  exact assemble c hp f (by omega) _

end WilliamsSSE.Paper.Protected
end
