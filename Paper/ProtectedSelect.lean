import Paper.ProtectedGrow

/-! # Protecting all the short cycles and one of each remaining period -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Protected
open Williams Williams.Components Signed Periods Streams
open Matrix Function Finset
open Classical
variable {m n p d b k a i j r s w L u t : ℕ}
variable {A : Mat m m} {x y z : Seq m}
open Williams.Restriction.Windows (Same Repeats)
variable {F G : Finset (Seq m)} {N K e : ℕ}

theorem present (h : SG.Tail A e) (v : e < d) : ∃ x, OK A x ∧ period x = d := by
  let _ : NeZero d := ⟨by omega⟩
  have w := h d v
  rw [← exact_count,Finset.card_pos] at w
  obtain ⟨x,g⟩ := w
  exact ⟨x,(mem_exacts _).mp g⟩

theorem phase_period (h : period x = n+1) (g : y ∈ phases x (n+1)) :
    period y = n+1 := by
  obtain ⟨i,rfl⟩ := phase_iff.mp g
  exact (per_shift (by omega) _).trans h

theorem next [Nonempty (Fin m)] (a : Growth.Double A p) (hp : 0 < p)
    (h : SG.Tail A e) (l : e ≤ n) (c : Family A e (4*width p k) n F)
    (f : (n+1)*(n+1)+(n+1)*F.card < 2^k) :
    ∃ G, Family A e (4*width p k) (n+1) G := by
  by_cases b : 2*width p k ≤ n+1
  · obtain ⟨x,u,r,y,z⟩ := fresh a hp F b f
    refine ⟨_,c.add u r ?_ ?_⟩
    · intro v hv w hw g
      obtain ⟨i,rfl⟩ := phase_iff.mp hv
      obtain ⟨j,rfl⟩ := phase_iff.mp hw
      rw [y i j (fun a b => g _ (by omega))]
    intro v hv w hw g
    obtain ⟨i,rfl⟩ := phase_iff.mp hv
    exact (z i _ hw (fun a b => g _ (by omega))).elim
  obtain ⟨x,u,r⟩ := present h (show e < n+1 by omega)
  refine ⟨_,c.add u r ?_ ?_⟩
  · intro v hv w hw g
    have j := phase_period r hv
    have i := phase_period r hw
    exact short_eq (by omega) (by omega) (by omega) g
  intro v hv w hw g
  have j := phase_period r hv
  obtain ⟨_,s,t⟩ := c.members _ hw
  exact short_eq (by omega) s (by omega) g

theorem protect [Nonempty (Fin m)] (a : Growth.Double A p) (hp : 0 < p)
    (h : SG.Tail A e) (l : e ≤ K) (s : e+e ≤ 4*width p k)
    (f : K*K+K*((seed A e).card+K*K) < 2^k) :
    ∃ F, Family A e (4*width p k) K F := by
  suffices q : ∀ n, e ≤ n → n ≤ K → ∃ F, Family A e (4*width p k) n F from q K l le_rfl
  intro n g
  induction n,g using Nat.le_induction with
  | base => exact fun _ => ⟨_,first s⟩
  | succ n t ih =>
    intro b
    obtain ⟨F,c⟩ := ih (by omega)
    exact next a hp h t c (lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul b b)
      (Nat.mul_le_mul b (c.small.trans (by gcongr <;> omega)))) f)

end WilliamsSSE.Paper.Protected
end
