import Paper.LocalEdge

/-! # Uniform vertex and edge sizes in a localized component -/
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

theorem Directs.mono (l : H ≤ N) {P Q : Mat n} (z : Directs w d H X Y P Q) :
    Directs w d N X Y P Q := by
  obtain ⟨j,F,G,u,rfl,rfl⟩ := z
  exact ⟨_,_,_,u.mono l,rfl,rfl⟩

theorem Travel.mono (l : H ≤ N) {P Q : Mat n} (z : Travel w d H X Y P Q) :
    Travel w d N X Y P Q := by
  induction z with
  | edge a => exact .edge (a.imp (Directs.mono l) (Directs.mono l))
  | join _ _ x y => exact x.join y

def first (n K : ℕ) := transition n K 2
def room (n K d : ℕ) := K+2+d+first n K+n*(d*first n K)
def span (n K d : ℕ) := cap n (room n K d)
def envelope (n K d H : ℕ) := 2+H+first n K+span n K d
def width (n K H : ℕ) := H+transition n K H
def total (n K d H : ℕ) := width n K (envelope n K d H)

structure Enough (n K d H : ℕ) : Prop where
  two : 2 ≤ H
  initial : first n K ≤ H
  inclusion : span n K d ≤ H

theorem enough (n K d H : ℕ) : Enough n K d (envelope n K d H) := by
  constructor <;> unfold envelope <;> omega

theorem usable (n K d H : ℕ) : H ≤ envelope n K d H := by unfold envelope;omega

def Fits (T : ι → Endo V) (L : AddSubgroup V) (H : ℕ) (b : Basis (Fin n) ℚ V) :=
  Integral L b ∧ Vertex H (tuple T b)

omit [Fintype ι] in
theorem Fits.mono (l : H ≤ N) (p : Fits T L H b) : Fits T L N b := ⟨p.1,vertex l p.2⟩

variable [FiniteDimensional ℚ V]

structure Control (T : ι → Endo V) (S : Endo V) (w : ι → ℤ) (d : ℕ) (C : ℚ) (K : ℕ) : Prop where
  timer : Timer T S w d
  rules : Rules T C
  split : Splits T C K
  bounds : Threshold V C K K

variable (p : Control T S w d C K)
include p

theorem Control.standard (l : Nice L T C) (q : finrank ℚ V = n) :
    ∃ b : Basis (Fin n) ℚ V, Fits T L (first n K) b := by
  obtain ⟨a,v⟩ := l.regular
  exact representative q l.model p.split p.bounds v

theorem Control.change (l : Nice L T C) (q : Enough n K d H)
    (x : Fits T L H b) (y : Fits T L H c) :
    Travel w d (width n K H) (tuple T b) (tuple T c) (swap b c) (swap c b) := by
  obtain ⟨a,r,u⟩ := start l.model p.rules x.1 x.2
  obtain ⟨t,s,v⟩ := start l.model p.rules y.1 y.2
  have h : (2:ℚ) ≤ H := by exact_mod_cast q.two
  have g := ordinary w d (Nat.le_add_left _ H)
    (exact_transition l.model p.split p.bounds h r s u v)
  rw [represents x.1 y.1 (identity _),represents y.1 x.1 (identity _)] at g
  exact g

end WilliamsSSE.Paper.Local
end
