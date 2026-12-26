import Paper.TimeSolve

/-! # Reading the variable dimensions and columns of a frame -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset Williams.PositiveDelay
namespace Stair
variable {m k l r i N : X → ℕ} {F : ∀ x, Pivot.Z (m x) (m x)}
  {G : ∀ x, Pivot.Z (n x) (n x)} {U : ∀ x, Pivot.Z (m x) (n x)}
  {h : ∀ x, 0<N x} {C D : ∀ x, Frame (m x)}

structure Readable (Γ : View X) {m : X → ℕ} (C : ∀ x, Frame (m x)) : Prop where
  rank : Brief Γ (fun x => (C x).rank)
  mat : Entries Γ (fun x => (C x).mat)

namespace Readable

theorem pull (p : Readable Γ C) (w : Query Δ Γ) :
    Readable Δ (fun y => C (w y)) := ⟨p.rank.pull w,p.mat.pull w⟩

theorem congr (p : Readable Γ C) (e : ∀ x, C x=D x) : Readable Γ D := funext e ▸ p

theorem branch {P : X → Prop} (t : Test Γ P)
    (p : Readable (Γ.sub P) (fun x => C x))
    (q : Readable (Γ.sub fun x => ¬P x) (fun x => C x)) : Readable Γ C :=
  ⟨.branch t p.rank q.rank,.branch t p.mat q.mat⟩

theorem ite {P : X → Prop} [DecidablePred P] (t : Test Γ P)
    (p : Readable Γ C) (q : Readable Γ D) :
    Readable Γ (fun x => if P x then C x else D x) := by
  apply branch t
  · exact (p.pull (.incl _ _)).congr fun z => (if_pos z.property).symm
  exact (q.pull (.incl _ _)).congr fun z => (if_neg z.property).symm

theorem id (p : Brief Γ m) : Readable Γ (fun x => Frame.id (m x)) := ⟨p,.one⟩

theorem basis (p : Entries Γ U) (a : Brief Γ m) (b : Brief Γ n) :
    Readable Γ (fun x => (⟨(Pivot.select (U x)).k,ColumnBasis.basis (U x)⟩ : Frame (m x))) :=
  ⟨(p.select a b).length,p.basis a b⟩

theorem middle (p : Entries Γ F) (q : Entries Γ U)
    (a : Brief Γ m) (b : Brief Γ n) (d : Brief Γ i) :
    Readable Γ (fun x => Stair.middle (F x) (U x) (i x)) :=
  basis (q.join (p.pow d a) b.can) a (b.add a)

theorem between (p : Entries Γ F) (q : Entries Γ U)
    (a : Brief Γ m) (b : Brief Γ n) (s : Brief Γ l) (t : Readable Γ C) (d : Brief Γ i) :
    Readable Γ (fun x => Stair.between (F x) (U x) (l x) (C x) (i x)) :=
  ite (d.can.eq (.lit 0)) (id a) (ite (d.can.eq s.can) t (middle p q a b d))

theorem dual (p : Readable Γ C) (q : Entries Γ U) (a : Brief Γ m) :
    Readable Γ (fun x => Stair.dual (C x) (U x)) :=
  ⟨p.rank,(p.mat.solve q a p.rank).transpose⟩

end Readable

end Stair

end WilliamsSSE.Paper.Fast
end
