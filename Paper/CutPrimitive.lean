import Paper.CutPassage

/-! # Consecutive loops on the home vertices suffice after trimming -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ConnectedCut
open Williams Williams.Components Williams.Subdivision Matrix
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {F : ℕ → Matrix I I ℕ} {e : Expansion F} {m n k p : ℕ}
  {B : Matrix J J ℕ} {U : Matrix (I ⊕ e.R) J ℕ} {V : Matrix J (I ⊕ e.R) ℕ}

open Filter

structure Star (F : ℕ → Matrix I I ℕ) (o : I) : Prop where
  enter : ∀ i, ∃ d : ℕ, F d i o ≠ 0
  leave : ∀ i, ∃ d : ℕ, F d o i ≠ 0
  consecutive : ∃ d : ℕ, F d o o ≠ 0 ∧ F (d+1) o o ≠ 0

variable {o : I}

theorem Star.loops (h : Star F o) (e : Expansion F) :
    ∀ᶠ n : ℕ in atTop, (e.graph^n) (.inl o) (.inl o) ≠ 0 := by
  obtain ⟨d,t,u⟩ := h.consecutive
  filter_upwards [eventually_ge_atTop ((d+1)*(d+1+1))] with n b
  obtain ⟨a,c,rfl⟩ := Components.consecutive (d+1) b
  exact path_join (loop_repeat (pulse e t) a) (loop_repeat (pulse e u) c)

theorem Star.paths (h : Star F o) (e : Expansion F) (i j : I) :
    ∀ᶠ n : ℕ in atTop, (e.graph^n) (.inl i) (.inl j) ≠ 0 := by
  obtain ⟨m,t⟩ := h.enter i
  obtain ⟨d,v⟩ := h.leave j
  obtain ⟨l,u⟩ := eventually_atTop.1 (h.loops e)
  filter_upwards [eventually_ge_atTop (m+1+(d+1)+l)] with n b
  rw [show n = m+1 + (n-(m+1+(d+1))) + (d+1) by omega]
  exact path_join (path_join (pulse e t) (u _ (by omega))) (pulse e v)

theorem Star.dense (h : Star F o) (r : Lag e.graph B U V k) (hb : Recurrent B) (i j : J) :
    ∀ᶠ n : ℕ in atTop, (B^n) i j ≠ 0 := by
  obtain ⟨a,s,_,x,_⟩ := visit r hb i
  obtain ⟨b,_,t,_,y⟩ := visit r hb j
  obtain ⟨l,u⟩ := eventually_atTop.1 (h.paths e a b)
  filter_upwards [eventually_ge_atTop (s+l+t+k)] with n hn
  let d := n-(s+t+k)
  have a := through x (through (u d (by unfold d; omega)) y)
  rw [show n=s+d+t+k by unfold d; omega,← r.round,pow_add,pow_add]
  simpa only [Matrix.mul_assoc] using a

theorem Star.primitive (h : Star F o) (r : Lag e.graph B U V k) (hb : Recurrent B) :
    PrimitiveGraph B := by
  obtain ⟨n,hn,v⟩ := ((eventually_ge_atTop k).and (h.loops e)).exists
  rw [← Nat.sub_add_cancel hn,← (r.delay (n-k)).first] at v
  obtain ⟨j,_⟩ := via_rect v
  have q : ∀ᶠ t : ℕ in atTop, ∀ a b, (B^t) a b ≠ 0 :=
    eventually_all.mpr fun a => eventually_all.mpr (h.dense r hb a)
  obtain ⟨t,pos,w⟩ := ((eventually_gt_atTop 0).and q).exists
  exact ⟨⟨j⟩,t,pos,w⟩

end WilliamsSSE.Paper.ConnectedCut
end
