import Paper.TimeMatrixLoop
import Paper.RegisterCoeff

/-! # Computing the coefficients from one border of a square matrix -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset IntegralDet
open Machine (Board front front_zero front_next front_bound front_last)
variable {m k : X → ℕ} {A : ∀ x, Board (n x)}

theorem Entries.leading (p : Entries Γ A) (h : ∀ x, m x ≤ n x) :
    Entries Γ fun x => Machine.leading (A x) (h x) := by
  intro Y Δ v i j t r
  exact p v (i:=fun y => Fin.castLE (h _) (i y)) (j:=fun y => Fin.castLE (h _) (j y)) t r

theorem Entries.row {B : ∀ x, Board (n x+1)}
    (p : Entries Γ B) (r : Can Γ n) :
    Entries Γ fun x => rowBlock (B x) := by
  intro Y Δ v i j _ t
  exact p v (i:=fun _ => Fin.last _) (j:=fun y => (j y).castSucc) (r.pull v) t

theorem Entries.col {B : ∀ x, Board (n x+1)}
    (p : Entries Γ B) (r : Can Γ n) :
    Entries Γ fun x => colBlock (B x) := by
  intro Y Δ v i j s _
  exact p v (i:=fun y => (i y).castSucc) (j:=fun _ => Fin.last _) s (r.pull v)

theorem Entries.inner {B : ∀ x, Board (n x+1)} (p : Entries Γ B) :
    Entries Γ fun x => sectionMat (B x) := by
  intro Y Δ v i j s t
  exact p v (i:=fun y => (i y).castSucc) (j:=fun y => (j y).castSucc) s t

theorem Entries.corner {B : ∀ x, Board (n x+1)} (p : Entries Γ B) (r : Can Γ n) :
    Signed Γ fun x => tip (B x) :=
  p.get (i:=fun _ => Fin.last _) (j:=fun _ => Fin.last _) r r

theorem Entries.border {B : ∀ x, Board (n x+1)} (p : Entries Γ B) (r : Brief Γ n) (s : Brief Γ k) :
    Signed Γ fun x => item (B x) (k x) := by
  apply Signed.branch s.can.zero
  · refine (Signed.lit 1).congr fun y => ?_
    rw [y.property,item]
  let w := Query.incl Γ fun x => k x≠0
  apply Signed.branch ((s.can.pull w).eq (.lit 1))
  · let z := Query.incl (Γ.sub fun x => k x≠0) fun y => k (w y)=1
    refine ((Entries.corner (n:=fun y => n (w (z y))) (p.pull (w.comp z))
      (r.can.pull (w.comp z))).minus).congr fun y => ?_
    change -tip (B (w (z y))) = item (B (w (z y))) (k (w (z y)))
    rw [show k (w (z y))=1 from y.property,item]
  · let z := Query.incl (Γ.sub fun x => k x≠0) fun y => k (w y)≠1
    let v := w.comp z
    have q : Entries ((Γ.sub fun x => k x≠0).sub fun y => k (w y)≠1) (fun y => B (v y)) := p.pull v
    have h := r.pull v
    have e := (Entries.row (n:=fun y => n (v y)) q h.can).mul
      ((Entries.inner (n:=fun y => n (v y)) q).pow ((s.pull v).sub (.lit 2)) h) h
    have u := e.mul (Entries.col (n:=fun y => n (v y)) q h.can) h
    refine ((u.get (i:=fun _ => 0) (j:=fun _ => 0) (Can.lit 0) (Can.lit 0)).minus).congr
      fun y => ?_
    have a : k (v y) ≠ 0 := y.val.property
    have b : k (v y) ≠ 1 := y.property
    have t : k (v y)-2+2=k (v y) := by omega
    change _ = item (B (v y)) (k (v y))
    conv => rhs; rw [← t,item,power_eq]

end WilliamsSSE.Paper.Fast
end
