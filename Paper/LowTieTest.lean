import Paper.LowWeak

/-! # The two possible nonzero rotations when both vertex sequences are constant -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
variable {r s : ℕ}

abbrev LEpair (a b : Fin r) (x y : Fin s) := a < b ∨ a=b ∧ x ≤ y
abbrev LTpair (a b : Fin r) (x y : Fin s) := a < b ∨ a=b ∧ x < y
abbrev starts (a b c : Fin r) (x y z : Fin s) :=
  LEpair a b x y ∧ LTpair a c x z

def plusTie (p q t : Fin r × Fin s) : ℤ :=
  yes (starts p.1 q.1 t.1 p.2 q.2 t.2 ∧ starts t.2 p.2 q.2 p.1 q.1 t.1)
def minusTie (p q t : Fin r × Fin s) : ℤ :=
  yes (starts p.1 q.1 t.1 p.2 q.2 t.2 ∧ starts q.2 t.2 p.2 t.1 p.1 q.1)

theorem plus_cases (a b c : Fin r) (x y z : Fin s) :
    (starts a b c x y z ∧ starts z x y a b c) ↔
    ((a=b ∧ a < c) ∧ z ≤ x ∧ x ≤ y) ∨ ((a < b ∧ a < c) ∧ z ≤ x ∧ z ≤ y) := by
  unfold starts LEpair LTpair
  omega

theorem minus_cases (a b c : Fin r) (x y z : Fin s) :
    (starts a b c x y z ∧ starts y z x c a b) ↔
    (((a=c ∧ a < b) ∧ y ≤ x ∧ x < z) ∨ ((a < b ∧ a < c) ∧ y < x ∧ y < z)) ∨
      ((a < c ∧ c < b) ∧ y=x ∧ y < z) := by
  unfold starts LEpair LTpair
  omega

theorem plus_eq (p q t : Fin r × Fin s) :
    plusTie p q t = combine sameLow (fun x y z => weakRise z x y) p q t +
      combine fork (fun x y z => weakFork z x y) p q t := by
  unfold plusTie combine sameLow weakRise fork weakFork
  rw [plus_cases,yes_or (by omega),yes_and (_ ∧ _),yes_and (_ ∧ _)]

theorem minus_eq (p q t : Fin r × Fin s) :
    minusTie p q t = combine (fun a b c => sameLow a c b) (fun x y z => mixedRise y x z) p q t +
      combine fork (fun x y z => fork y x z) p q t +
      combine (fun a b c => rise a c b) (fun x y z => sameLow y x z) p q t := by
  unfold minusTie combine sameLow mixedRise fork rise
  rw [minus_cases,yes_or (by omega),yes_or (by omega),yes_and (_ ∧ _),yes_and (_ ∧ _),
    yes_and (_ ∧ _)]

end WilliamsSSE.Paper.LowPeriods
end
