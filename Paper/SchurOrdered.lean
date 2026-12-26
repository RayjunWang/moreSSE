import Paper.SchurShear

/-! # The ordered determinant lift with one spare position -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

def left (M : Table (RingAt N)) (p : ℕ) : Vec (RingAt N) :=
  fun i => M i p * recip (M p p)

def right (M : Table (RingAt N)) (p : ℕ) : Vec (RingAt N) :=
  fun i => M p i * recip (M p p)

def eliminate (M : Table (RingAt N)) (p : ℕ) : Table (RingAt N) :=
  fun i j => M i j-left M p i*M p j

def diagWord (M : Table (RingAt N)) (p k : ℕ) :=
  H p k (M p p) (recip (M p p))

def lift (k : ℕ) : List ℕ → Table (RingAt N) → St (RingAt N)
  | [], _ => 1
  | p::l, M => (family _).col p (left M p) l *
      (lift k l (eliminate M p) * (diagWord M p k * (family _).row p (right M p) l))

theorem absent (pq : p ≠ q) (pk : p ≠ k) (qk : q ≠ k) (kn : k ∉ l)
    (pn : p ∉ l) (qn : q ∉ l) (nd : l.Nodup) (x : RingAt N) :
    Commute (root p q x) (lift k l M) := by
  induction l generalizing M with
  | nil => exact Commute.one_right _
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at kn pn qn
    rw [List.nodup_cons] at nd
    have ip := Ne.symm pn.1
    have iq := Ne.symm qn.1
    have ik := Ne.symm kn.1
    have sw (a b : RingAt N) : Commute (root p q x) (swap i k a b) := by
      have f : Commute (root p q x) (root i k a) :=
        (family _).apart pq ik pk iq.symm _ _
      have g : Commute (root p q x) (root k i (-b)) :=
        (family _).apart pq ik.symm ip.symm qk _ _
      exact (f.mul_right g).mul_right f
    rw [lift]
    apply Commute.mul_right
    · exact (family _).col_apart nd.1 qn.2 pq ip.symm _ _
    apply (ih kn.2 pn.2 qn.2 nd.2).mul_right
    apply Commute.mul_right ((sw _ _).mul_right (sw _ _))
    apply Commute.inv_right
    apply Roots.col_comm
    intro j hj
    have ij : i ≠ j := fun e => nd.1 (e ▸ hj)
    have pj : p ≠ j := fun e => pn.2 (e ▸ hj)
    exact (family _).apart pq ij pj iq.symm _ _

end WilliamsSSE.Paper.SchurLift
end
