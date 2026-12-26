import Paper.NamedBoxes

/-! # A scanned lag gives a realized character and every short lag has a scan entry -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Named
open Williams Williams.PositiveDelay Williams.Components Stationary Matrix
open WilliamsSSE.Signed (Mat Chain)
variable {m n p k j q i N c d : ℕ} {A : Mat m m} {B : Mat n n} {D₁ : Mat p p}
  {U : Mat m n} {V : Mat n m} {P : Mat n p}
  {X : ZMat m n} {Y : ZMat n m} {Z : ZMat n p} {u v : SG.Vector N}
open Williams.LagSearch
variable {K : ℕ}

variable (r : Reader N)

theorem scan_iff (t : SG.Vector N → Bool) :
    scan r A B K t=true ↔ ∃ (x : Box (limit A B K)) (y : Box (limit B A K))
      (h : Lag A B (value x) (value y) (K+(K+K))), t (r.lag h).2 = true := by
  simp only [scan,any_iff]
  apply exists_congr
  intro x
  apply exists_congr
  intro y
  split
  · rename_i h
    exact ⟨fun p => ⟨lag_check_iff.mp h,p⟩,fun ⟨_,p⟩ => p⟩
  rename_i h
  exact ⟨by simp,fun ⟨p,_⟩ => False.elim (h (lag_check_iff.mpr p))⟩

theorem scan_sound {t : SG.Vector N → Bool} (p : scan r A B K t=true) :
    ∃ v, Occurs A B N v ∧ t v=true := by
  obtain ⟨_,_,g,w⟩ := (scan_iff r t).mp p
  exact ⟨_,bill_mem g (r.charged g),w⟩

theorem includes_scan {G : AddSubgroup (SG.Vector N)}
    [DecidablePred (· ∈ G)] (t : r.clock A ∈ G) (h : scan r A A K (fun x => decide (x ∉ G))=false) :
    Includes A N K G := by
  rw [r.exact_clock] at t
  refine ⟨t,?_⟩
  intro k le U V w
  obtain ⟨x,y,e,p⟩ := normal_pair w le
  refine ⟨(r.lag p).2,?_,(r.lag p).1+K,?_⟩
  · by_contra g
    have l := (scan_iff (A:=A) (B:=A) (K:=K) r (fun x => decide (x ∉ G))).mpr
      ⟨x,y,p,decide_eq_true g⟩
    rw [h] at l
    contradiction
  rw [pow_add,Matrix.mul_assoc,← e]
  exact r.exact_lag p

end WilliamsSSE.Paper.Named
end
