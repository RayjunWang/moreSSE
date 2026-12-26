import Paper.RegisterRows

/-! # The contribution of one counter value -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {N : X → ℕ} {F H : ∀ x, SG.Vector (N x)} {S : X → Prop}
open Williams.StationaryTriangles WilliamsSSE.LocalTest Counting
variable {P : ∀ x, Rect (m x) (n x)} {Q : ∀ x, Rect (n x) (m x)}
variable {z : ∀ x, Records (N x) (m x) (n x) (d x)}

variable [∀ x, NeZero (d x)]

theorem Named.statistic (q : Named Γ (fun x => codes (N x) (m x) (n x) (d x)) z)
    (s : Can Γ m) (t : Can Γ n) (p : Can Γ N) (r : Short Γ N) (c : Can Γ d) (l : Short Γ d)
    (h : ∀ x i, valid (N x) (P x) (Q x) (z x i)) :
    Colors Γ (fun x => (Periods.statistic (SG.rotation (N x) (d x))
      (SG.sign (N x) (d x))).value
        (fun i => Counting.read (N x) (P x) (Q x) (z x i) (h x i))) := by
  apply TrackKnown.combine _ _ c p r
  · intro Y Δ v i b
    exact ((q.pull v).piece (s.pull v) (t.pull v) (p.pull v)
      (r.pull v) (l.pull v) b.inl).edge (fun y => h (v y) _)
  · intro Y Δ v i b
    exact ((q.pull v).piece (s.pull v) (t.pull v) (p.pull v)
      (r.pull v) (l.pull v) (b.inr (c.pull v))).edge (fun y => h (v y) _)

theorem Named.contribution (q : Named Γ (fun x => codes (N x) (m x) (n x) (d x)) z)
    (s : Can Γ m) (t : Can Γ n) (p : Can Γ N) (r : Short Γ N) (c : Can Γ d) (l : Short Γ d)
    (h : Entries Γ P) (k : Entries Γ Q) :
    Colors Γ (fun x => contribution (N x) (P x) (Q x) (d x) (z x)) := by
  classical
  apply Colors.branch (q.validRows s t p r c l h k)
  · let v := Query.incl Γ (fun x => ∀ i, valid (N x) (P x) (Q x) (z x i))
    refine ((q.pull v).statistic (P:=fun y => P (v y)) (Q:=fun y => Q (v y))
      (s.pull v) (t.pull v) (p.pull v) (r.pull v) (c.pull v) (l.pull v)
      (fun y => y.property)).congr fun y => ?_
    rw [Counting.contribution,dif_pos y.property]
    rfl
  · exact Colors.zero.congr fun y => by rw [Counting.contribution,dif_neg y.property]

end WilliamsSSE.Paper.Machine
end
