import Paper.LocalUniform

/-! # Exact transitions along arbitrary chains of comparable lattices -/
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

abbrev Route (w : ι → ℤ) (d K H : ℕ) (T : ι → Endo V) (b c : Basis (Fin n) ℚ V) :=
  Travel w d (width n K H) (tuple T b) (tuple T c) (swap b c) (swap c b)

theorem combine (x : Route w d K H T b c) (y : Route w d K H T c e) :
    Route w d K H T b e := by
  have p := x.join y
  rw [swap_swap,swap_swap] at p
  exact p

variable [FiniteDimensional ℚ V] (p : Control T S w d C K)
include p

theorem Control.bridge (l : Nice L T C) (m : Nice M T C) (q : Enough n K d H)
    (u : M ≤ L) (v : Contains d L M) (s : Into S L M)
    (x : Fits T L (first n K) b) :
    ∃ c : Basis (Fin n) ℚ V, Fits T M H c ∧ Route w d K H T b c := by
  have f : finrank ℚ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  let N := room n K d
  obtain ⟨a,r,z⟩ := start l.model p.rules x.1 x.2
  have o : Short M T C ((d*first n K:ℕ):ℚ) a :=
    ⟨restrict u r,span_scaled p.timer.pos v z.2⟩
  have g : n*(d*first n K) ≤ N := by unfold N room;omega
  obtain ⟨c,t⟩ := Forms.choose f m.model o g
  have w' : (first n K:ℚ) ≤ N := by exact_mod_cast (show first n K ≤ N by unfold N room;omega)
  have b' : chosen L N a b := ⟨z.1,expand w' z.2⟩
  have a' : C ≤ N := p.bounds.action.trans (by
    exact_mod_cast (show K ≤ N by unfold N room;omega))
  have i := adjacent p.timer l.model m.model r b' t u v s a' (by unfold N room;omega)
  exact ⟨c,⟨t.1,vertex q.inclusion (tuple_bound m.model o.1 a' t.1 t.2)⟩,
    i.mono (q.inclusion.trans (Nat.le_add_right ..))⟩

theorem Control.along (l : Nice L T C) (q : Enough n K d H)
    (h : Descent T S d L M) (x : Fits T L H b) (y : Fits T M H c) :
    Route w d K H T b c := by
  have f : finrank ℚ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  induction h generalizing b c with
  | same => exact p.change l q x y
  | @step L M u v z s =>
    have m := inherited l u v p.timer.pos z
    obtain ⟨b',x'⟩ := p.standard l f
    obtain ⟨c',y',a⟩ := p.bridge l m q u z s x'
    exact combine (combine (p.change l q x (x'.mono q.initial)) a) (p.change m q y' y)
  | trans a _ i j =>
    have m := a.nice p.timer.pos l
    obtain ⟨e,k⟩ := p.standard m f
    exact combine (i l x (k.mono q.initial)) (j m (k.mono q.initial) y)

end WilliamsSSE.Paper.Local
end
