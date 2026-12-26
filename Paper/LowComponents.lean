import Paper.SecondEvaluate

/-! # Separating the first two nontrivial sign and rotation coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}

def atLevel (k : ℕ) : SG.Vector (k+1) →+ Fin (k+1) :=
  AddMonoidHom.mk' (fun v => v (Fin.last k)) fun _ _ => rfl

theorem read_sign {L M G H : Type} [Fintype L] [LinearOrder L] [LinearOrder M]
    [AddCommGroup G] [AddCommGroup H] (w : G →+ H) (z : G) (e : L ≃ M) :
    w (Orbits.sign z e) = Orbits.sign (w z) e := by
  simp [Orbits.sign,Orbits.inv,map_sum,apply_ite w]

theorem sign_zero {L M G : Type} [Fintype L] [LinearOrder L] [LinearOrder M]
    [AddCommGroup G] (e : L ≃ M) : Orbits.sign (0:G) e=0 := by
  simp [Orbits.sign,Orbits.inv]

theorem first_sign : atLevel 1 (SG.sign 2 1)=1 := by
  rw [SG.link,SG.link 2 (1+1),SG.outside 2 ((1+1)+(1+1)) (by decide),
    SG.beyond 2 ((1+1)+(1+1)) (by decide),AddMonoidHom.zero_apply,zero_add,add_zero]
  rfl

theorem last_sign2 : atLevel 1 (SG.sign 2 2)=0 := by
  rw [SG.link,SG.outside 2 (2+2) (by decide),SG.beyond 2 (2+2) (by decide),
    AddMonoidHom.zero_apply,zero_add,map_zero]

theorem last_sign3 (d : ℕ) : atLevel 2 (SG.sign 3 d)=0 := by
  have u := congrArg (atLevel 2) (SG.twice 3 d)
  rw [map_add,map_zero] at u
  exact (show ∀ x : Fin 3, x+x=0 → x=0 by decide) _ u

theorem level (k : ℕ) (d : ℕ) [NeZero d] (P : Mat m n) (Q : Mat n m) :
    atLevel k (SG.level (k+1) (fun i => crossing i P Q) d) =
      atLevel k (SG.rotation (k+1) d (crossing d P Q).iso.index) +
        Orbits.sign (atLevel k (SG.sign (k+1) d)) (crossing d P Q).iso.perm := by
  rw [SG.level,Iso.cost,map_add,read_sign]

theorem index_eq (d : ℕ) [NeZero d] (P : Mat m n) (Q : Mat n m) :
    (crossing d P Q).iso.index = ∑ x : Track d P Q, charge (fun i => -i) x := by
  have e := (aligned d P Q).rotation_total (AddMonoidHom.id (Fin d))
  rw [rotation_sum] at e
  exact e.symm

theorem second (P : Mat m n) (Q : Mat n m) :
    atLevel 1 ((SG.rule 2).cost (ints P) (ints Q)) =
      (∑ x : Track 1 P Q, ∑ y : Track 1 P Q, Orders.parity (1:Fin 2) x y) +
      ∑ x : Track 2 P Q, charge (fun i => -i) x := by
  rw [SG.natural,SG.price_eq,Fin.sum_univ_two,map_add]
  change atLevel 1 (SG.level 2 (fun i => crossing i P Q) 1) +
    atLevel 1 (SG.level 2 (fun i => crossing i P Q) 2) = _
  have a := (aligned 1 P Q).inversion_total (1:Fin 2)
  rw [inversion_sum] at a
  rw [level,level,first_sign,last_sign2,sign_zero,add_zero,a,← index_eq]
  have b (x : Fin 1) : atLevel 1 (SG.rotation 2 1 x)=0 := rfl
  rw [b,zero_add]
  rfl

theorem third (P : Mat m n) (Q : Mat n m) :
    atLevel 2 ((SG.rule 3).cost (ints P) (ints Q)) =
      ∑ x : Track 3 P Q, charge (fun i => -i) x := by
  rw [SG.natural,SG.price_eq,Fin.sum_univ_three,map_add,map_add]
  change atLevel 2 (SG.level 3 (fun i => crossing i P Q) 1) +
    atLevel 2 (SG.level 3 (fun i => crossing i P Q) 2) +
    atLevel 2 (SG.level 3 (fun i => crossing i P Q) 3) = _
  rw [level,level,level,last_sign3,last_sign3,last_sign3,sign_zero,sign_zero,sign_zero,
    add_zero,add_zero,add_zero,← index_eq]
  have b (x : Fin 1) : atLevel 2 (SG.rotation 3 1 x)=0 := rfl
  have c (x : Fin 2) : atLevel 2 (SG.rotation 3 2 x)=0 := rfl
  rw [b,c,zero_add,zero_add]
  rfl

end WilliamsSSE.Paper.LowPeriods
end
