import Paper.ProtectedRecover

/-! # Separation of all circular addresses and exactness of the period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)

def Distinguishes (w d : ℕ) (x : Seq m) : Prop :=
  ∀ i j : Fin d, Same w (shift^[i.val] x) (shift^[j.val] x) → i=j

variable {F : Finset (Seq m)} {C : Coding A p b d} {g : Bits b}

theorem separate_lt (a : ∀ c, ¬Bad C k F c g) (l : 2*width p k ≤ d)
    {i j : Fin d} (u : i.val < j.val)
    (h : Same (2*width p k) (shift^[i.val] (C.feed g)) (shift^[j.val] (C.feed g))) :
    False := by
  by_cases v : j.val-i.val + width p k ≤ d
  · apply echo_free a j (j.val-i.val) (by omega) (by omega) v
    intro r e
    have q := h r e
    rw [Streams.iterate,Streams.iterate] at q
    rw [show j.val+r+d-(j.val-i.val)=r+i.val+d by omega,repeats (C.closed g),
      add_comm j.val r]
    exact q.symm
  apply echo_free a i (d-(j.val-i.val)) (by omega) (by omega) (by omega)
  intro r e
  have q := h r e
  rw [Streams.iterate,Streams.iterate] at q
  rw [show i.val+r+d-(d-(j.val-i.val))=r+j.val by omega,add_comm i.val r]
  exact q

theorem different (a : ∀ c, ¬Bad C k F c g) (l : 2*width p k ≤ d) :
    Distinguishes (2*width p k) d (C.feed g) := by
  intro i j h
  rcases lt_trichotomy i.val j.val with t|t|t
  · exact (separate_lt a l t h).elim
  · exact Fin.ext t
  exact (separate_lt a l t (fun r e => (h r e).symm)).elim

theorem least (a : Distinguishes w d x) (h : IsPeriodicPt shift d x) (e : 0 < d) :
    period x = d := by
  have u : period x ≤ d := Nat.le_of_dvd e h.minimalPeriod_dvd
  by_contra g
  have p : 0 < period x := h.minimalPeriod_pos e
  have f : shift^[period x] x = x := isPeriodicPt_minimalPeriod _ _
  have t := a ⟨period x,by omega⟩ ⟨0,e⟩ (by
    change Same w (shift^[period x] x) x
    rw [f]
    exact fun _ _ => rfl)
  exact p.ne' (congrArg Fin.val t)

end WilliamsSSE.Paper.Protected
end
