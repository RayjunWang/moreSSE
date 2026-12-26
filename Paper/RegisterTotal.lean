import Paper.RegisterFeed

/-! # Register programs of bounded width admit total extensions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {F : X → Feed}

theorem Can.clipped (p : Term) (s : Can Γ b) (w : Short Γ b) (h : Feeds Γ b F)
    (t : Can Γ a) : Can Γ (fun x => p.clipped (b x) (F x) (a x)) := by
  have cap : Can Γ (fun x => 2^b x) := (Can.lit 2).power s w
  induction p generalizing X with
  | input => exact t.minimum cap
  | lit c => exact (Can.lit c).minimum cap
  | binary o u v r k => exact (r s w h t cap).cut_op (k s w h t cap) cap o
  | zero u v m r k i => exact (r s w h t cap).zero.ite (k s w h t cap) (i s w h t cap)
  | bind u v r k => exact k s w h (r s w h t cap) cap
  | ask u r => exact (h 0 (.id Γ) (r s w h t cap) (fun _ => u.clipped_le ..)).minimum cap
  | outer u r => exact r s w h.pop t cap
  | loop u v m r k l =>
    let step := fun x i z => m.clipped (b x) (F x) (Nat.pair (a x) (Nat.pair i z))
    refine (r s w h t cap).fold (u:=fun x => walk (v.clipped (b x) (F x) (a x)) (step x))
      (k s w h t cap) ⟨_,w.bound,?_⟩ ?_
    · rintro x (_|i) _
      · exact v.clipped_le ..
      · exact m.clipped_le ..
    intro Y Δ q i c _ j
    exact l (s.pull q) (w.pull q) (h.pull q) ((t.pull q).pair (c.pair j)) (cap.pull q)
  | table u v m r k l =>
    let step := fun x G d i => m.clipped (b x) (stack G (F x)) (Nat.pair (a x) (Nat.pair d i))
    refine ((r s w h t cap).minimum s).table (D:=fun x _ i => i ≤ 2^b x)
      (u:=fun x d => pages (step x) (d+1))
      (w.mono (fun _ => min_le_right ..)).bound (k s w h t cap)
      (fun _ => v.clipped_le ..) ⟨_,w.bound,fun _ _ _ _ hi => ⟨hi,m.clipped_le ..⟩⟩ ?_
    intro Y Δ q d i c j _ _ prior
    exact l (s.pull q) (w.pull q) ((h.pull q).pages c prior)
      ((t.pull q).pair (c.pair j)) (cap.pull q)

theorem Can.extend (h : Can Γ f) (e : ∀ x, Γ.env x=[]) (t : Can Δ Δ.size)
    {tag : Y → ℕ} (k : Can Δ tag) :
    ∃ g, Can Δ g ∧ ∀ y x, tag y=Γ.tag x → Δ.size y=Γ.size x → g y=f x := by
  obtain ⟨p,q,r⟩ := h
  have z : Feeds Δ (fun y => q.eval (Δ.size y)) (fun _ _ _ => 0) := fun _ _ _ _ _ _ _ => .lit 0
  refine ⟨_,Can.clipped p (t.polynomial q) (Short.iff.mpr ⟨q,fun _ => le_rfl⟩) z k,?_⟩
  intro y x u v
  rw [u,v]
  exact (r x).agrees (by simp [Extends,e])

end WilliamsSSE.Paper.Machine
end
