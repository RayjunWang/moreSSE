import Paper.TimeInteger

/-! # Polynomial time for Euclidean division of signed numbers -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

variable {r s t : X → ℤ} {S : X → Prop}
open Finset

theorem Signed.choose (p : Test Γ S) [DecidablePred S] (q : Signed Γ r) (v : Signed Γ s) :
    Signed Γ fun x => if S x then r x else s x := by
  refine ⟨(Test.ite p q.pos v.pos).congr ?_,(Test.ite p q.neg v.neg).congr ?_⟩
  all_goals intro x;split <;> rfl

theorem Signed.branch (p : Test Γ S) (q : Signed (Γ.sub S) fun y => r y)
    (v : Signed (Γ.sub fun y => ¬ S y) fun y => r y) : Signed Γ r :=
  ⟨p.branch q.pos v.pos,p.branch q.neg v.neg⟩

theorem Signed.by_positive (p : Signed Γ r) (q : Signed Γ s) (h : ∀ x, 0<s x) :
    Signed Γ fun x => r x/s x := by
  have v := (p.add ((Signed.natural p.neg).mul q)).pos
  apply Signed.difference (v.div q.pos) p.neg
  intro x
  have w := h x
  have z : 0 ≤ r x + ((-r x).toNat:ℤ)*s x := by
    have := Int.mul_le_mul_of_nonneg_left (show 1 ≤ s x by omega)
      (show 0 ≤ ((-r x).toNat:ℤ) by omega)
    omega
  rw [Int.natCast_ediv,Int.toNat_of_nonneg z,Int.toNat_of_nonneg w.le,
    Int.add_mul_ediv_right _ _ w.ne',add_sub_cancel_right]

theorem Signed.div (p : Signed Γ r) (q : Signed Γ s) : Signed Γ fun x => r x/s x := by
  apply Signed.branch (q.eq (.lit 0))
  · exact (Signed.lit 0).congr fun y => by rw [y.property,Int.ediv_zero]
  · let v := Query.incl Γ fun x => s x ≠ 0
    have d := (p.pull v).by_positive (Signed.natural (q.abs.pull v))
      (fun y => by have : s (v y) ≠ 0 := y.property; omega)
    refine (Signed.choose ((q.pull v).lt (.lit 0)) d.minus d).congr fun y => ?_
    change (if s (v y) < 0 then -(r (v y) / ((s (v y)).natAbs:ℤ))
      else r (v y) / ((s (v y)).natAbs:ℤ)) = r (v y)/s (v y)
    split
    next h => rw [show ((s (v y)).natAbs:ℤ) = -s (v y) by omega,Int.ediv_neg,neg_neg]
    next h => rw [show ((s (v y)).natAbs:ℤ) = s (v y) by omega]

theorem Signed.mod (p : Signed Γ r) (q : Signed Γ s) : Signed Γ fun x => r x%s x :=
  (p.sub ((p.div q).mul q)).congr fun x => by have := Int.emod_add_ediv_mul (r x) (s x);omega

theorem Signed.dvd (p : Signed Γ r) (q : Signed Γ s) : Test Γ fun x => r x ∣ s x :=
  ((q.mod p).eq (.lit 0)).congr fun _ => Int.dvd_iff_emod_eq_zero.symm

end WilliamsSSE.Paper.Fast
end
