import Paper.TimeEliminate

/-! # Readable sign columns and a bounded augmented matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.PositiveDelay Matrix Finset WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open Machine (toggleEntry)
open Sweep
variable {m k l : X → ℕ} {E : ∀ x, Mat (m x) (m x)}
  {C : ∀ x, Sweep.Field (n x)} {F H : ∀ x, SG.Vector (n x)}
  {i : ∀ x, Fin (n x)} {j : ∀ x, Fin (n x+1)}

def SignTable (Γ : View X) {n : X → ℕ} (C : ∀ x, Sweep.Field (n x)) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {j : ∀ y, Fin (n (v y)+1)},
    Index Δ j → Colors Δ fun y => C (v y) (j y)

def signCode {N : ℕ} (C : Sweep.Field N) : Pivot.Z (N+1) N :=
  Matrix.of fun i j => ((C i j).val:ℤ)

theorem sign_bound {N : ℕ} (C : Sweep.Field N) : Pivot.Small N (signCode C) := by
  intro i j
  have p := (C i j).isLt
  exact (show (C i j).val ≤ N by omega).trans Nat.lt_two_pow_self.le

theorem SignTable.get (w : SignTable Γ C) (r : Index Γ j) :
    Colors Γ fun x => C x (j x) := w (Query.id _) r

theorem SignTable.pull (w : SignTable Γ C) (v : Query Δ Γ) :
    SignTable Δ fun y => C (v y) := by
  intro Z Θ u i b
  exact w (v.comp u) b

theorem SignTable.store (w : SignTable Γ C) : Entries Γ fun x => signCode (C x) := by
  intro Y Δ v i j r s
  exact .natural ((w v r).get s)

theorem SignTable.read (w : Entries Γ fun x => signCode (C x)) : SignTable Γ C := by
  intro Y Δ v i r Z Θ q j s
  exact (w (v.comp q) (r.pull q) s).pos.congr fun _ => Int.toNat_natCast _

theorem Colors.zeroAt (p : Colors Γ F) (a : Index Γ i) :
    Test Γ fun x => F x (i x)=0 := by
  refine (p.get a).zero.congr fun x => ?_
  exact ⟨fun h => Fin.ext h,fun h => by rw [h];rfl⟩

theorem Colors.mask (p : Colors Γ F) (w : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ n) :
    Colors Γ fun x => Sweep.mask (E x) (n x) (F x) := by
  intro Y Δ v i r
  have q := (w.pull v).census (a.pull v) (r.brief (d.pull v))
  refine (q.zero.ite (p v r) (.lit 0)).congr fun y => ?_
  simp only [Sweep.mask,AddMonoidHom.coe_mk,ZeroHom.coe_mk]
  split <;> rfl

theorem SignTable.initial (p : Colors Γ F) (w : Entries Γ fun x => ints (E x))
    (a : Brief Γ m) (d : Brief Γ n) :
    SignTable Γ fun x => seed (E x) (F x) := by
  intro Y Δ v j r
  apply Colors.mask _ (w.pull v) (a.pull v) (d.pull v)
  apply Colors.branch (r.can.lt (d.can.pull v))
  · let u := Query.incl Δ fun y => (j y).val < n (v y)
    let t := v.comp u
    have s : Index (Δ.sub fun y => (j y).val < n (v y)) (n:=fun y => n (t y))
        fun y => ⟨(j (u y)).val,y.property⟩ := r.can.pull u
    have q := (w.pull t).census (a.pull t) (s.brief (d.pull t))
    have f := s.can.add (.lit 1)
    exact (Colors.ite (f.lt q) (Colors.sign (d.pull t) f) .zero).congr
      fun y => by rw [dif_pos y.property];rfl
  · exact (p.pull (v.comp (Query.incl _ _))).congr fun y => by rw [dif_neg y.property];rfl

end WilliamsSSE.Paper.Fast
end
