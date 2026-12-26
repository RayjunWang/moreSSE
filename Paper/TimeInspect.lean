import Paper.TimeGrow

/-! # The first invertible enlargement in row-major order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset Matrix
open Pivot (Panel)
open Machine.Binary (encode)
variable {m k : X → ℕ} {A : ∀ x, Pivot.Z (m x) (n x)}
  {p : ∀ x, Panel (m x) (n x)}

section
variable {m n : ℕ}

def success (p : Panel m n) (A : Pivot.Z m n) (i : Fin m × Fin n) :=
  decide (((p.grow i).block A).det≠0)

def enlarge (p : Panel m n) (A : Pivot.Z m n) :=
  match p.next A with
  | none => p
  | some i => p.grow i

end

def pairs (m n : X → ℕ) (x : X) : Fin (m x*n x) ≃ Fin (m x) × Fin (n x) :=
  finProdFinEquiv.symm

theorem first_eq (p : ∀ x, Panel (m x) (n x)) (A : ∀ x, Pivot.Z (m x) (n x)) (x : X) :
    firstValue (pairs m n) (fun x => success (p x) (A x)) x = (p x).next (A x) := by
  rw [Panel.next,row_order]
  rfl

theorem Available.enlarge (w : Available Γ p) (u : Entries Γ A)
    (r : Brief Γ m) (s : Brief Γ n) :
    Can Γ fun x => panel (Fast.enlarge (p x) (A x)) := by
  refine (r.mul s).findCase (e:=pairs m n) (P:=fun x => success (p x) (A x)) ?_
    w.store ?_ ?_
  · intro Y Δ v i c
    let t := (grid r s).pull v
    have k : Known (grid (r.pull v) (s.pull v)) (fun y => pairs m n (v y) (i y)) :=
      t.atIndex (k:=i) c
    have l := (w.pull v).grow k.fst k.snd
    exact (((l.block (u.pull v)).det l.length).eq (.lit 0)).not.congr
      fun _ => decide_eq_true_iff.symm
  · intro x h
    rw [first_eq] at h
    rw [Fast.enlarge,h]
  intro Y Δ v i c h
  let t := (grid r s).pull v
  have k : Known (grid (r.pull v) (s.pull v)) (fun y => pairs m n (v y) (i y)) :=
    t.atIndex (k:=i) c
  refine ((w.pull v).grow k.fst k.snd).store.congr fun y => ?_
  have e := h y
  rw [first_eq] at e
  rw [Fast.enlarge,e]

end WilliamsSSE.Paper.Fast
end
