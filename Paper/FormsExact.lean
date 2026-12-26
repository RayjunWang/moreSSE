import Paper.FormsPull

/-! # The graph represents all integral isomorphisms with their exact matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forms
open Module WilliamsSSE.Lattice
variable {V ι : Type} [AddCommGroup V] [Module ℚ V]
  {L : AddSubgroup V} {T : ι → Endo V} {a : Gauge V}
  {C B R : ℚ} {H n : ℕ} {b : Basis (Fin n) ℚ V} {i : Fin n}
  {v w : V}
variable {d e : Basis (Fin n) ℚ V} {A U : Matrix (Fin n) (Fin n) ℤ}
  {F G : Endo V}
open Matrix
variable {N K : ℕ} {c : Gauge V}
variable {X Y Z : Tuple ι n} {J W : Square n}

theorem Arrow.symm (x : Arrow X Y A U) : Arrow Y X U A := by
  refine ⟨x.right,x.left,fun i => ?_⟩
  calc
    Y i*U = U*(A*Y i)*U := by rw [← mul_assoc,x.right,one_mul]
    _ = U*X i := by rw [← x.law,← mul_assoc,mul_assoc,x.left,mul_one]

theorem Arrow.trans (x : Arrow X Y A U) (y : Arrow Y Z J W) :
    Arrow X Z (A*J) (W*U) :=
  ⟨by rw [mul_assoc,← mul_assoc J,y.left,one_mul,x.left],
   by rw [mul_assoc,← mul_assoc U,x.right,one_mul,y.right],
   fun i => by rw [← mul_assoc,x.law,mul_assoc,y.law,mul_assoc]⟩

theorem Edge.symm (x : Edge N X Y A U) : Edge N Y X U A :=
  ⟨x.toArrow.symm,x.dst,x.src,x.back,x.small⟩

theorem Walk.arrow (x : Walk N X Y A U) : Arrow X Y A U := by
  induction x with
  | sing h => exact h.toArrow
  | join _ _ a b => exact a.trans b

theorem Walk.symm (x : Walk N X Y A U) : Walk N Y X U A := by
  induction x with
  | sing h => exact .sing h.symm
  | join _ _ a b => exact b.join a

theorem Walk.vertices (x : Walk N X Y A U) : Vertex N X ∧ Vertex N Y := by
  induction x with
  | sing h => exact ⟨h.src,h.dst⟩
  | join _ _ a b => exact ⟨a.1,b.2⟩

theorem exact_iff [Fintype ι] [FiniteDimensional ℚ V]
    (h : Model L T) (s : Splits T C R) (k : Threshold V C R K)
    (t : Rules T C) (x : Integral L b) (u : 2 ≤ (H:ℚ))
    (p : Vertex H (tuple T b)) (q : Vertex H Y) :
    Arrow (tuple T b) Y A U ↔ Walk (transition n K H) (tuple T b) Y A U := by
  refine ⟨fun e => ?_,Walk.arrow⟩
  obtain ⟨d,y,l,r,g⟩ := pull h x e
  subst Y
  obtain ⟨a,ra,xa⟩ := start h t x p
  obtain ⟨c,rc,yc⟩ := start h t y q
  rw [← l,← r]
  exact exact_transition h s k u ra rc xa yc

theorem bounded [Fintype ι] [FiniteDimensional ℚ V]
    (h : Model L T) (s : Splits T C R) (k : Threshold V C R K)
    (t : Rules T C) (x : Integral L b) :
    ∃ Y A U, Vertex (transition n K 2) Y ∧ Arrow (tuple T b) Y A U := by
  obtain ⟨a,p⟩ := detects t b
  have e : finrank ℚ V = n := (finrank_eq_card_basis b).trans (Fintype.card_fin n)
  obtain ⟨d,y,w⟩ := representative e h s k (controlled h t x p)
  exact ⟨_,_,_,w,inverse x y,inverse y x,equation h x y⟩

end WilliamsSSE.Paper.Forms
end
