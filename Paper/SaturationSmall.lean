import Paper.SaturationRot

/-! # Small lift of an arbitrary relative class in the original dimension -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence
variable {e : I ↪ ℕ} {v y : St (RingAt k)} {P Q T D : Matrix I I Z}
  {a b : I → M}

open Williams.Layer
variable {i j l : I} {c : ℝ}
  {X Y : (n : ℕ) → St (RingAt n)}
  {x y : (n : ℕ) → RingAt n}

theorem small (size : 4 ≤ Fintype.card I) (hr : 0 < r) (h : r < 1) (hc : 0 < c)
    (hn : 0 < N) (hk : N ≤ k) {d : St (RingAt N)} (hd : Relative (aug hn) d) :
    ∃ (i : I) (e : I ↪ ℕ) (P : Matrix I I Z) (v : St (RingAt k)),
      Relative (aug (hn.trans_le hk)) v ∧ push (downgrade hk) v = d ∧
        Lift e v P ∧ Fixed P i ∧ Jet k (castM P) 1 ∧ Bound r c (castM P - 1) := by
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ N from hn)
  subst N
  obtain ⟨a,rfl⟩ := all_rotations l hd
  obtain ⟨e,i,g⟩ := support size
  obtain ⟨R,t,b⟩ := exists_between h
  have hp := (hr.trans t).le
  obtain ⟨K,u⟩ := BoundedLift.digits hp b g 1 l a
  obtain ⟨n,kn,δ⟩ := shrink_time hr t (K+1) hc k
  obtain ⟨P,L,j,p⟩ := u n
  have v := combine_relative (hn.trans_le hk) 1 l a
  have w := combine_relative (hn.trans_le (hk.trans kn)) 1 l a
  have low := L.descend kn
  rw [combine_push] at low
  exact ⟨i,e,P,_,v,combine_push hk 1 l a,low,j,Bridge.flat (low.low v.1),
    (shrink hr t (Bridge.flat (L.low w.1)) (p.sub hp (.one _))).relax δ⟩

end WilliamsSSE.Paper.Saturation
end
