import Paper.Capped
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! # A short integer combination of the minor determinants -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.MinorWeights
open Finset

theorem prime_count {D : ℕ} (h : D ≠ 0) : D.primeFactors.card ≤ Nat.clog 2 D := by
  have a := Finset.prod_le_prod' (s:=D.primeFactors) (f:=fun _ => 2) (g:=id)
    (fun p hp => (Nat.mem_primeFactors.mp hp).1.two_le)
  simp only [Finset.prod_const,id_eq] at a
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp
    ((a.trans (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (Nat.prod_primeFactors_dvd _))).trans
      (Nat.le_pow_clog (by decide) D))

variable {X : Type} [Fintype X] {f : X → ℤ} {A : ℕ} {a : X}

omit [Fintype X] in
theorem assemble (f : X → ℤ) (s : Finset ℕ) (pick : ℕ → X) (c : ℕ → ℤ) (v : ℤ) (a : X) :
    ∃ (n : ℕ) (select : Fin n → X) (w : Fin n → ℤ),
      n = s.card + 1 ∧
      ∑ i, w i * f (select i) = ∑ p ∈ s, c p * f (pick p) + v*f a := by
  let Y := Option {p // p ∈ s}
  let e := (Fintype.equivFin Y).symm
  let g : Y → X := fun z => Option.elim z a (fun p => pick p.val)
  let t : Y → ℤ := fun z => Option.elim z v (fun p => c p.val)
  refine ⟨Fintype.card Y,g ∘ e,t ∘ e,by rw [Fintype.card_option,Fintype.card_coe],?_⟩
  change ∑ i, (fun y => t y * f (g y)) (e i) = _
  refine (e.sum_comp (fun y => t y * f (g y))).trans ?_
  rw [Fintype.sum_option,add_comm]
  exact congrArg (fun z => z + v*f a) (sum_coe_sort s (fun i => c i*f (pick i)))

theorem sparse (d : Distinguished f A a) :
    ∃ (n : ℕ) (select : Fin n → X) (w : Fin n → ℤ),
      n ≤ A.primeFactors.card + 1 ∧
      ∑ i, w i * f (select i) = (divisor f:ℤ) := by
  have : Nonempty X := ⟨a⟩
  let m := A/divisor f
  let g : ℤ := divisor f
  have eq : m * divisor f = A := Nat.div_mul_cancel d.dvd
  have hm : m ≠ 0 := fun z => d.nz (by rw [← eq,z,zero_mul])
  obtain ⟨u,hu⟩ := exists_selection f A
  let z (p : ℕ) := f (u p) / g
  let v := lifted m z
  have h : Right m v z := right hm (fun p hp => selected d hp (hu p))
  let b := (1-total m v z)/m
  obtain ⟨n,t,w,c,r⟩ := assemble f m.primeFactors u (coefficient m v) b a
  refine ⟨n,t,w,?_,?_⟩
  · rw [c]
    exact Nat.add_le_add_right (card_le_card (Nat.primeFactors_mono
      (show m ∣ A from ⟨_,eq.symm⟩) d.nz)) 1
  · have k : (m:ℤ)*g = f a := by
      rw [d.value]
      unfold g
      exact_mod_cast eq
    have y : ∀ p, z p*g = f (u p) := fun p => Int.ediv_mul_cancel (divides f (u p))
    have q : total m v z + b*m = 1 := combination hm h
    calc
      _ = _ := r
      _ = (total m v z + b*m)*g := by
        rw [add_mul,total,sum_mul,mul_assoc b,k]
        simp only [mul_assoc,y]
      _ = _ := by rw [q,one_mul]

end WilliamsSSE.Paper.MinorWeights
