import Paper.ComparisonAction
import Mathlib.GroupTheory.OrderOfElement

/-! # A short list of generators suffices in every finite image -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {G H : Type} [Group G] [Group H] {k : ℕ} {σ : G →* H}
  {l : List G} {T : Set G} {x : G} {y : H}

def pool (σ : G →* H) (l : List G) :=
  Submonoid.closure (σ '' {x | x ∈ l})

theorem accept (σ : G →* H) (h : x ∈ l) : σ x ∈ pool σ l :=
  Submonoid.subset_closure ⟨x,h,rfl⟩

theorem append_le (σ : G →* H) (x : G) : pool σ l ≤ pool σ (x::l) :=
  Submonoid.closure_le.mpr (by
    rintro _ ⟨u,h,rfl⟩
    exact accept σ (List.mem_cons_of_mem _ h))

variable [Finite H]

theorem twice (a : σ x ∉ pool σ l) :
    2*Nat.card (pool σ l) ≤ Nat.card (pool σ (x::l)) := by
  let P := pool σ l
  let Q := pool σ (x::l)
  have u : P ≤ Q := append_le _ _
  have b : σ x ∈ Q := accept _ (List.mem_cons_self ..)
  have c (v : P) : σ x*v.val ∉ P := by
    intro h
    have hv : v.val⁻¹ ∈ P := by
      let t := Nat.card H-1
      have w : v.val^t*v.val=1 := by
        rw [← pow_succ,Nat.sub_add_cancel Nat.card_pos,pow_card_eq_one']
      rw [← eq_inv_of_mul_eq_one_left w]
      exact P.pow_mem v.property _
    exact a (by simpa only [mul_assoc,mul_inv_cancel,mul_one] using P.mul_mem h hv)
  let f : Bool × P → Q := fun z =>
    if z.1 then ⟨σ x*z.2.val,Q.mul_mem b (u z.2.property)⟩ else ⟨z.2.val,u z.2.property⟩
  have i : Function.Injective f := by
    rintro ⟨_|_,m⟩ ⟨_|_,n⟩ e
    · exact Prod.ext rfl (Subtype.ext (congrArg (fun q : Q => (q:H)) e))
    · exact (c n ((show m.val=σ x*n.val from congrArg Subtype.val e) ▸ m.property)).elim
    · exact (c m ((show n.val=σ x*m.val from congrArg Subtype.val e.symm) ▸ n.property)).elim
    · exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show σ x*m.val=σ x*n.val from
        congrArg Subtype.val e)))
  have t := Nat.card_le_card_of_injective f i
  rw [Nat.card_prod,Nat.card_eq_fintype_card (α:=Bool),Fintype.card_bool] at t
  exact t

end WilliamsSSE.Paper.Comparison
end
