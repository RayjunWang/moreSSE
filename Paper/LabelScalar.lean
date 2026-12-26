import Paper.LabelInverse
import Paper.TimeParameter

/-! # The factorial scale, integer Perron value and scalar weights -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast.Materialize
open Williams WilliamsSSE.Bridge Polynomial
open WilliamsSSE.Paper.Factorial
variable {U V : Type} {Γ : View U} {Δ : View V}
variable {n d b a i : U → ℕ} {F G : U → Z}
open Williams.Layer Symbols
open scoped Fin.CommRing
variable {N : ℕ} {v : ∀ x, SG.Vector (n x)}

theorem cost (b : Brief Γ n) : Brief Γ (fun x => Factorial.cost (n x)) := by
  have t := (Brief.lit 2).mul (b.mul b)
  exact (t.add ((b.add (.lit 1)).mul (t.add (.lit 1)))).add (.lit 1)

theorem budget (b : Brief Γ n) : Brief Γ (fun x => Factorial.bits (n x)) :=
  ((Brief.lit 7).mul (cost b)).add (.lit 12)

theorem piece (b : Brief Γ n) : Can Γ (fun x => Factorial.piece (n x)) :=
  (b.factorial.power (.lit 2)).mul ((budget b).exp.add (.lit 1))

theorem rate (b : Brief Γ n) : Can Γ (fun x => Factorial.rate (n x)) :=
  (((Can.lit 6).mul b.can).sub b.can).mul ((Can.lit 3).mul (piece b))

theorem chunk (b : Brief Γ n) (h : Brief Γ i) :
    Can Γ (fun x => Factorial.chunk (n x) (i x)) :=
  (b.can.lt h.can).ite ((piece b).mul ((rate b).power (h.sub (.lit 1)))) (.lit 0)

theorem levels (b : Brief Γ n) : Brief Γ fun x => span (n x)+1 :=
  (((Brief.lit 6).mul b).sub (.lit 1)).add (.lit 1)

theorem scalar_coeff (b : Brief Γ n) (h : Brief Γ i) :
    Signed Γ fun x => (seed (n x)).coeff (i x + 1) := by
  have u := chunk b (h.add (.lit 1))
  refine (Signed.choose (h.can.lt (levels b).can) (Signed.natural u) (.lit 0)).congr fun x => ?_
  exact (Renewal.series_coeff ..).symm

end WilliamsSSE.Paper.Fast.Materialize
end
