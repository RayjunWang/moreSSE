import Paper.LowLoopTriple

/-! # Local integer contributions to the low-period coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}

def yes (p : Prop) : ℤ := if p then 1 else 0

theorem yes_of {p : Prop} (h : p) : yes p = 1 := if_pos h
theorem yes_not {p : Prop} (h : ¬p) : yes p = 0 := if_neg h

def tag (x : Edge P Q) := token x.src x.dst x.mid x.a x.b

def other (x y : Edge P Q) := token x.mid y.mid x.dst x.b y.a

def invert (x y : Edge P Q) : ℤ := yes (tag x < tag y ∧ other y y < other x x)

def turn (x y : Edge P Q) : ℤ := yes (tag x < tag y ∧ other y x < other x y)

abbrev first3 (x y z : Edge P Q) := tag x ≤ tag y ∧ tag x < tag z
abbrev next3 (x y z : Edge P Q) := other x y ≤ other y z ∧ other x y < other z x

def move (x y z : Edge P Q) : ℤ :=
  yes (first3 x y z ∧ next3 z x y) - yes (first3 x y z ∧ next3 y z x)

theorem count_fixed {x y : Edge P Q} (a : x.dst=x.src) (b : y.dst=y.src) :
    Orders.parity (1:Fin 2) (fun _ : Fin 1 => x) (fun _ => y) = (invert x y : Fin 2) := by
  have e (u v : Fin 1 → Token n m) :
      (∃ i j, Least (rank u) i ∧ Least (rank v) j ∧ rank v j < rank u i) ↔ v 0 < u 0 := by
    constructor
    · rintro ⟨i,j,_,_,lt⟩
      rw [Subsingleton.elim i 0,Subsingleton.elim j 0] at lt
      exact rank_one.mp lt
    exact fun lt => ⟨0,0,least_one _,least_one _,rank_one.mpr lt⟩
  have cl (z : Edge P Q) (h : z.dst=z.src) : Closed (fun _ : Fin 1 => z) := fun _ => h
  simp only [Orders.parity,cl x a,cl y b,Inverts,least_one,true_and]
  let u : Track 1 P Q := fun _ => x
  let v : Track 1 P Q := fun _ => y
  have a₁ := rank_one (x:=front u) (y:=front v)
  have a₂ := e (back u) (back v)
  have l := and_congr a₁ a₂
  change _ = ((yes (front u 0 < front v 0 ∧ back v 0 < back u 0)) : Fin 2)
  split
  · next h => rw [yes_of (l.mp h), Int.cast_one]
  next h => rw [yes_not (mt l.mpr h), Int.cast_zero]

theorem count_two (x y : Edge P Q) (a : x.dst=y.src) (b : y.dst=x.src) :
    charge (fun i => -i) (![x,y] : Track 2 P Q) = (turn x y : Fin 2) := by
  have cl : Closed (![x,y] : Track 2 P Q) := by
    intro i;fin_cases i
    · exact a
    exact b
  rw [charge,if_pos cl,motion,Fin.sum_univ_two]
  simp only [neg_zero,ite_self,zero_add,least_two]
  change (if tag x < tag y ∧ other y x < other x y then (-1:Fin 2) else 0) = _
  rw [show (-1:Fin 2)=1 by decide]
  unfold turn yes
  split <;> simp_all

theorem count_three (x y z : Edge P Q) (a : x.dst=y.src) (b : y.dst=z.src) (c : z.dst=x.src) :
    charge (fun i => -i) (![x,y,z] : Track 3 P Q) = (move x y z : Fin 3) := by
  have cl : Closed (![x,y,z] : Track 3 P Q) := by
    intro i;fin_cases i
    · exact a
    · exact b
    exact c
  rw [charge,if_pos cl,motion,Fin.sum_univ_three]
  simp only [neg_zero,ite_self,zero_add,least0,least1,least2]
  change (if first3 x y z ∧ next3 y z x then (-1:Fin 3) else 0) +
    (if first3 x y z ∧ next3 z x y then (-2:Fin 3) else 0) = _
  rw [show (-2:Fin 3)=1 by decide]
  unfold move yes
  split_ifs <;> norm_num

end WilliamsSSE.Paper.LowPeriods
end
