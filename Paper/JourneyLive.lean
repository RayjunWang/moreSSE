import Paper.JourneyTrim

/-! # A nonnegative route to a recurrent endpoint -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}
open Prescription (slope offset height Growth)
variable {c : ℕ}

theorem natural_ints {I J : Type} (A : Matrix I J ℕ) : natural (ints A) = A := by
  ext i j
  exact Int.toNat_natCast _

def Live : Goal := fun _ D => Good D ∧ Components.Recurrent (natural D)

theorem find_live (A : Matrix (Fin m) (Fin m) ℕ) (u : ∀ i j, A i j ≤ 2^c) :
    ∃ r, ∃ e : r ≤ m, ∃ T : Board r, Live r T ∧ Found True (height m c) (ints A) (pad e e T) := by
  have a : Growth A (slope m c) (offset m c 0) := by
    simpa only [offset,Nat.mul_zero] using Growth.initial u
      (show Fintype.card (Fin m) + c ≤ slope m c by simp [Prescription.slope])
  obtain ⟨k,e,D,z,h⟩ := trim (le_refl m) (Equiv.refl _) a (by omega)
  have v : (A.submatrix (Equiv.refl _) (Equiv.refl _)) = A := rfl
  rw [v,pad_self] at h
  refine ⟨k,e,ints D,⟨good_ints _,by rwa [natural_ints]⟩,h.found ?_⟩
  have b : c ≤ height m c := by unfold height Prescription.slope;omega
  exact (show Pivot.Small c (ints A) from Prescription.cast_width u).weaken b

theorem from_step {P : Pivot.Z m r} {Q : Pivot.Z r m} (u : Good P) (v : Good Q) :
    Subdivision.SSE (natural (P*Q)) (natural (Q*P)) := by
  have h := Subdivision.SSE.pair (natural P) (natural Q)
  rw [← natural_ints (natural P*natural Q),← natural_ints (natural Q*natural P),
    ints_mul,ints_mul,ints_nat u,ints_nat v] at h
  exact h

theorem from_route {i j : Point m b} (v : Relation.ReflTransGen (Edge True) i j) :
    Subdivision.SSE (natural (dest i)) (natural (dest j)) := by
  induction v with
  | refl => exact .same _
  | tail _ h a =>
    apply a.join
    rw [h.1]
    exact from_step (h.2 trivial).1 (h.2 trivial).2

theorem remove_pad (e : r≤m) {B : Board r} (u : Good B) :
    Subdivision.SSE (natural (pad e e B)) (natural B) := by
  have v := from_step (embed_good e) (u.mul (show Good (embed e)ᵀ from fun i j => embed_good e j i))
  rwa [← Matrix.mul_assoc,Matrix.mul_assoc B,retract,Matrix.mul_one] at v

end Journey

end WilliamsSSE.Paper.Machine
end
