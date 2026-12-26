import Paper.RegisterNewton

/-! # A common linear combination for all coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset MinorWeights
variable {d m p e : X → ℕ} {z : X → ℤ}

namespace Catalogue
variable {I : Type} [Fintype I] (C : Catalogue I) (f : I → ℤ)
    {A p : ℕ} {a : I}

def evaluate (A : ℕ) (a : I) (ψ : I → ℤ) : ℤ :=
  let m := A/divisor f
  let z := C.reduced f
  let v := lifted m z
  (∑ p ∈ m.primeFactors, coefficient m v p * ψ (C.pick f p)) +
    (1-total m v z)/m * ψ a

theorem value (h : Distinguished f A a) : C.evaluate f A a f=divisor f := by
  let m := A/divisor f
  let g : ℤ := divisor f
  have eq : m * divisor f = A := Nat.div_mul_cancel h.dvd
  have hm : m ≠ 0 := fun z => h.nz (by rw [← eq,z,zero_mul])
  let z := C.reduced f
  let v := lifted m z
  have hv : Right m v z := right hm fun _ u => (C.chosen f h u).2
  let b := (1-total m v z)/m
  have k : (m:ℤ)*g=f a := by rw [h.value];unfold g;exact_mod_cast eq
  have y : ∀ p, z p*g=f (C.pick f p) := fun p => Int.ediv_mul_cancel (MinorWeights.divides ..)
  have q : total m v z+b*m=1 := combination hm hv
  change (∑ p ∈ m.primeFactors, coefficient m v p * f (C.pick f p))+b*f a=g
  calc
    _ = (total m v z + b*m)*g := by
      rw [add_mul,total,sum_mul,mul_assoc b,k]
      simp only [mul_assoc,y]
    _ = g := by rw [q,one_mul]

theorem linear (h : Distinguished f A a) :
    ∃ (n : ℕ) (select : Fin n → I) (w : Fin n → ℤ),
      n ≤ A.primeFactors.card+1 ∧
        ∀ ψ : I → ℤ, (∑ i, w i * ψ (select i)) = C.evaluate f A a ψ := by
  let m := A/divisor f
  let s := m.primeFactors
  let z := C.reduced f
  let v := lifted m z
  let b := (1-total m v z)/m
  let Y := Option {p // p ∈ s}
  let e := (Fintype.equivFin Y).symm
  let g : Y → I := fun x => Option.elim x a (fun p => C.pick f p.val)
  let t : Y → ℤ := fun x => Option.elim x b (fun p => coefficient m v p.val)
  refine ⟨Fintype.card Y,g ∘ e,t ∘ e,?_,?_⟩
  · rw [Fintype.card_option,Fintype.card_coe]
    have em : m ∣ A := ⟨_,(Nat.div_mul_cancel h.dvd).symm⟩
    exact Nat.add_le_add_right (card_le_card (Nat.primeFactors_mono em h.nz)) 1
  intro ψ
  change ∑ i, (fun y => t y * ψ (g y)) (e i) = _
  refine (e.sum_comp (fun y => t y*ψ (g y))).trans ?_
  rw [Fintype.sum_option,add_comm]
  exact congrArg (fun r => r + b*ψ a)
    (sum_coe_sort s (fun i => coefficient m v i * ψ (C.pick f i)))
end Catalogue

end WilliamsSSE.Paper.Machine
end
