import Paper.LocalBetween

/-! # The graph connects any two mutually localized bases with their exact transition -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Module WilliamsSSE.Lattice Forms
variable {ι : Type} {n K N H d δ k : ℕ}
  {X Y Z : Tuple ι n} {w : ι → ℤ} {A B : Forms.Square n}
variable {V : Type} [AddCommGroup V] [Module ℚ V]
  {L M J : AddSubgroup V} {T : ι → Endo V} {S : Endo V}
  {C R : ℚ} {a : Gauge V} {b c e : Basis (Fin n) ℚ V}
variable [Fintype ι]

theorem nice (p : Rules T C) (m : Stable T L) (x : Integral L b) : Nice L T C := by
  have l : Model L T := by
    refine ⟨?_,m⟩
    apply top_unique
    rw [← b.span_eq]
    exact Submodule.span_mono (Set.range_subset_iff.mpr x.1)
  obtain ⟨a,u⟩ := detects p b
  exact ⟨l,a,controlled l p x u⟩

theorem meet (q : Timer T S w d) (l : Stable T L) (m : Stable T M)
    (p : Into (S^k) L M) : Descent T S d L (L ⊓ M) := by
  have g : Stable T (L ⊓ M) :=
    fun i x h => ⟨l i x h.1,m i x h.2⟩
  have t (j : ℕ) : Keeps L (S^j) := by
    induction j with
    | zero => rw [pow_zero]; exact identity _
    | succ j ih =>
      rw [pow_succ']
      exact fun x h => q.keeps l _ (ih x h)
  exact time_descent (k:=k) q l g inf_le_left fun x h => ⟨t _ x h,p _ h⟩

variable [FiniteDimensional ℚ V] (p : Control T S w d C K)
include p

theorem Control.compare (l : Stable T L) (m : Stable T M)
    (x : Fits T L H b) (y : Fits T M H c)
    (z : Iso w (tuple T b) (tuple T c) (swap b c) (swap c b)) :
    Travel w d (total n K d H) (tuple T b) (tuple T c) (swap b c) (swap c b) := by
  have f : finrank ℚ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  obtain ⟨j,v⟩ := (clears_iff p.timer l x.1 y.1).mp z.src
  obtain ⟨k,w⟩ := (clears_iff p.timer m y.1 x.1).mp z.dst
  have a := meet p.timer l m w
  have g := meet p.timer m l v
  rw [inf_comm M L] at g
  have i := nice p.rules l x.1
  have t := nice p.rules m y.1
  obtain ⟨e,s⟩ := p.standard (a.nice p.timer.pos i) f
  have q := enough n K d H
  exact combine (p.along i q a (x.mono (usable ..)) (s.mono q.initial))
    (p.along t q g (y.mono (usable ..)) (s.mono q.initial)).symm

end WilliamsSSE.Paper.Local
end
