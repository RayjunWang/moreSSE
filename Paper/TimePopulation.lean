import Paper.TimeCensus

/-! # Iterated trace subtraction gives the populations used by the subgroup test -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.PositiveDelay Matrix Finset WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open Machine (census_trace)
variable {m k l : X → ℕ} {E : ∀ x, Mat (m x) (m x)} {i : ∀ x, Fin (k x)}

theorem Values.prior {c : ∀ x, Fin (k x) → ℤ}
    (p : Values Γ c) (d : Brief Γ k) (a : Index Γ i) :
    Can Γ fun x => prior (c x) (i x) := by
  apply d.sumFin
  intro Y Δ v j r
  have s := a.pull v
  exact ((r.lt s).and ((r.can.add (.lit 1)).dvd (s.can.add (.lit 1)))).ite
    (p v r).pos (.lit 0)

theorem counts_step {M K : ℕ} (E : Mat M M) (l : ℕ) (i : Fin K) :
    (if i.val < l+1 then (↑((E^(i.val+1)).trace - prior (countsAt E K l) i):ℤ) else 0) =
      countsAt E K (l+1) i := by
  split
  next e =>
    rw [prior_eq _ _ (Nat.le_of_lt_succ e),census_trace,Nat.add_sub_cancel_left,countsAt,if_pos e]
  next e => rw [countsAt,if_neg e]

theorem Entries.counts (p : Entries Γ fun x => ints (E x)) (a : Brief Γ m)
    (d : Brief Γ k) : Values Γ (fun x => countsAt (E x) (k x) (k x)) := by
  have t : Can Γ (fun x => ∑ j ∈ range (k x), (E x ^ (j+1)).trace) := by
    apply d.sum
    intro Y Δ v j c e
    have b : Brief Δ j := ⟨c,(d.short.pull v).mono fun y => (e y).le⟩
    exact (p.pull v).tracePower (a.pull v) (b.add (.lit 1))
  refine Values.iterate (w:=fun x l => countsAt (E x) (k x) l) d d ?_ t.bound
    (fun _ _ _ i => counts_le _ _ i) ?_
  · intro Y Δ v i r
    exact (Signed.lit 0).congr fun y => by simp [countsAt]
  intro Y Δ v l c _ u Z Θ w j r
  let s := v.comp w
  have b := d.pull s
  have z := (p.pull s).tracePower (a.pull s) ((r.brief b).add (.lit 1))
  have q := (u.pull w).prior b r
  refine (Signed.choose (r.can.lt ((c.can.pull w).add (.lit 1))) (.natural (z.sub q))
    (.lit 0)).congr fun y => ?_
  exact counts_step (E (s y)) (l (w y)) (j y)

theorem Entries.census (p : Entries Γ fun x => ints (E x)) (a : Brief Γ m)
    (d : Brief Γ k) : Can Γ fun x => count (k x+1) (E x) := by
  have v : Index Γ fun x => Fin.last (k x) := d.can
  exact ((p.counts a (d.add (.lit 1))).get v).pos.congr fun _ => by simp [countsAt]

end WilliamsSSE.Paper.Fast
end
