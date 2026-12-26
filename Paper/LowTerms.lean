import Paper.LowLabelPairs

/-! # Local terms of the period-three formula -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
open Second
variable {A B C : Type}
open Williams.StationaryTriangles
variable {R R' : Rect m n} {S S' : Rect n m}
variable {i j u : Fin m} {k l t : Fin n}

def face (R : Rect m n) (S : Rect n m) (i j : Fin m) (k : Fin n) := R i k * S k j

abbrev mass (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) := face R S i i k

def freeTerm (R : Rect m n) (S : Rect n m) (i j u : Fin m) (k l t : Fin n) :=
  yes (Leads i j u) * (yes (Leads t k l) - yes (Leads l t k)) *
    (face R S i j k * face R S j u l * face R S u i t)

def rowTerm (R : Rect m n) (S : Rect n m) (i j u : Fin m) (k : Fin n) :=
  yes (i < j ∧ i < u) * (mass R S i k * mass R S j k * mass R S u k) +
    yes (i=j) * (yes (i < u) * (chooseTwo (mass R S i k+1) * mass R S u k))

def colTerm (R : Rect m n) (S : Rect n m) (i : Fin m) (k l t : Fin n) :=
  yes (k=t) * (yes (k < l) * (chooseTwo (mass R S i k) * mass R S i l))

def fixedTerm (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :=
  S k i * cubeDiv (R i k)

def block (R : Rect m n) (S : Rect n m) (i j u : Fin m) (k l t : Fin n) :=
  freeTerm R S i j u k l t +
    yes (Flat k l t)*rowTerm R S i j u k +
    yes (Flat i j u)*colTerm R S i k l t +
    yes (Flat i j u)*(yes (Flat k l t)*fixedTerm R S i k)

theorem free_source (R : Rect m n) (S : Rect n m) (i : Fin m) (k l t : Fin n) :
    freeTerm R S i i i k l t = 0 := by simp [freeTerm,Leads,yes]

theorem free_target (R : Rect m n) (S : Rect n m) (i j u : Fin m) (k : Fin n) :
    freeTerm R S i j u k k k = 0 := by simp [freeTerm]

theorem block_both (R : Rect m n) (S : Rect n m) (i : Fin m) (k : Fin n) :
    block R S i i i k k k = fixedTerm R S i k := by
  simp [block,free_source,Flat,rowTerm,colTerm,yes]

theorem block_source (R : Rect m n) (S : Rect n m) (i : Fin m) (y : ¬Flat k l t) :
    block R S i i i k l t = colTerm R S i k l t := by
  rw [block,free_source,yes_not y,yes_of (show Flat i i i from ⟨rfl,rfl⟩)]
  ring

theorem block_target (R : Rect m n) (S : Rect n m) (x : ¬Flat i j u) (k : Fin n) :
    block R S i j u k k k = rowTerm R S i j u k := by
  rw [block,free_target,yes_not x,yes_of (show Flat k k k from ⟨rfl,rfl⟩)]
  ring

theorem block_neither (R : Rect m n) (S : Rect n m) (x : ¬Flat i j u) (y : ¬Flat k l t) :
    block R S i j u k l t = freeTerm R S i j u k l t := by
  rw [block,yes_not x,yes_not y]
  ring

end WilliamsSSE.Paper.LowPeriods
end
