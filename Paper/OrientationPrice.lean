import Paper.OrientationMap

/-! # Reading a marked comparison as the label of an ordinary shift equivalence -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orientation
open Williams Williams.Components Williams.PositiveDelay WilliamsSSE.Bridge
open Matrix Polynomial
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {a b k l m n q : ℕ}
  {M : Type} [AddCommGroup M] [Module Z M] {g : I → M} {f : J → M} {x : M}

open Signed (Mat)

omit [DecidableEq I] [DecidableEq J] in
theorem route_point (p : Route A B g f) (j : J) : Point g (f j) := by
  obtain ⟨_,_,_,h⟩ := p
  exact transport h (name _ _)

section Finite
variable {N s t : ℕ} {C : Mat m m} {D : Mat n n} {u : Fin m → M} {v : Fin n → M}
  {P : Mat s s} {Q : Mat t t} {y : Fin s → M} {z : Fin t → M}

theorem price_actual (N : ℕ) (hc : PrimitiveGraph C) (hd : PrimitiveGraph D)
    (d : Model (turn (ints C)) u) (e : Model (turn (ints D)) v)
    (ne : x ≠ 0) (a : Point u x) (b : Point v x) :
    ∃ w : Stationary.Rep C D, Stationary.value N (Stationary.action w) =
      QuotientAddGroup.mk (price (SG.rule N) (ints C) (ints D) u v) := by
  obtain ⟨U,_,l,p⟩ := rect hc hd d e ne a b
  obtain ⟨V,_,r,q⟩ := rect hd hc e d ne b a
  obtain ⟨i,j,Z',w,c⟩ := lift_pair d e l r p q
  let o : Stationary.Rep C D := ⟨Z',V,i,j,w⟩
  obtain ⟨k,f⟩ := adjust_price d c (Stationary.chosen_spec N o)
  refine ⟨o,?_⟩
  rw [Stationary.value_of_cost (x:=o) (Stationary.chosen_spec N o),← f,
    QuotientAddGroup.mk_add,(QuotientAddGroup.eq_zero_iff _).mpr
      ((SG.group C N).nsmul_mem (tick_mem _ _) k),add_zero]

theorem compared (N : ℕ) (hc : PrimitiveGraph C) (hd : PrimitiveGraph D)
    (d : Model (turn (ints C)) u) (e : Model (turn (ints D)) v)
    (p : Route C P u y) (q : Route D Q v z)
    (i : Fin s) (j : Fin t) (eq : y i = z j) (ne : y i ≠ 0) :
    ∃ w : Stationary.Rep C D, Stationary.value N (Stationary.action w) =
      QuotientAddGroup.mk (price (SG.rule N) (ints P) (ints Q) y z) := by
  have b : Point v (y i) := eq.symm ▸ route_point q j
  obtain ⟨w,r⟩ := price_actual N hc hd d e ne (route_point p i) b
  have a := Phase.price_route d p N
  have h := Phase.price_route e q N
  rw [← SG.same_group w.lag] at h
  refine ⟨w,r.trans ?_⟩
  rw [price_add _ d (p.model d) e,price_add _ (p.model d) (q.model e) e,
    price_neg _ e (q.model e),QuotientAddGroup.mk_add,QuotientAddGroup.mk_add,
    QuotientAddGroup.mk_neg,(QuotientAddGroup.eq_zero_iff _).mpr a,
    (QuotientAddGroup.eq_zero_iff _).mpr h,neg_zero,add_zero,zero_add]

end Finite

end WilliamsSSE.Paper.Orientation
end
