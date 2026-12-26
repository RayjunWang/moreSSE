import Paper.TimeBorder

/-! # The leading-block recurrence in polynomial time -/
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

theorem coeff_width (p : Short Γ n) (q : Short Γ k) :
    Short Γ (fun x => coeffBits (n x) (n x) (k x) (n x)+1) := by
  have w := p.add ((p.add (q.add ((p.add q).mul p))).add q)
  exact ((((p.add (.const 1)).add w).mul p).add (.const 1))

theorem Entries.coefficients (h : Entries Γ A) (p : Brief Γ n) :
    Values Γ (fun x => front (A x) (n x)) := by
  obtain ⟨k,b,t⟩ := h.limit p p
  refine Values.iterate (w:=fun x => front (A x)) p (p.add (.lit 1)) ?_
    (coeff_width p.short b).bound (fun x _ e i => (front_bound _ i (t x) e).le) ?_
  · intro Y Δ v i c
    refine (Signed.choose c.can.zero (.lit 1) (.lit 0)).congr fun y => ?_
    exact (front_zero _ _).symm
  intro Y Δ v l r e prev Z Θ w i j
  let d := v.comp w
  have s := (j.brief ((p.add (.lit 1)).pull d)).add (.lit 1)
  let U (z : Z) (k : ℕ) := item (Machine.leading (A (d z)) (e (w z))) k *
    front (A (d z)) (l (w z)) (IntegralDet.before (i z) k)
  have a : StreamZ Θ (fun z => (i z).val+1) U := by
    intro T Ξ g k q u
    have k₀ : Brief Ξ k := ⟨q,(s.short.pull g).mono (fun x => (u x).le)⟩
    have c := (h.pull (d.comp g)).leading (fun x => e (w (g x)))
    have a := c.border (n:=fun x => l (w (g x))) (r.pull (w.comp g)) k₀
    have b := prev (w.comp g) (i:=fun x => IntegralDet.before (i (g x)) (k x))
      ((j.can.pull g).sub q)
    exact a.mul b
  exact (a.sum s).congr fun z => (front_next _ _ (e (w z))).symm

theorem Entries.det (h : Entries Γ A) (p : Brief Γ n) :
    Signed Γ fun x => (A x).det := by
  have u := (h.coefficients p).get (i:=fun x => Fin.last (n x)) p.can
  refine (p.can.parity.mul u).congr fun x => ?_
  rw [front_last,← determinant_eq]
  rfl

end WilliamsSSE.Paper.Fast
end
