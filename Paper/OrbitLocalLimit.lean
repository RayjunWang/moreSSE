import Paper.OrbitLevel
import Paper.OrbitPhaseLimit

/-! # The scalar criterion at every return and residue -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset Perron
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j k : I}
  {m n p q d a b r t N : ℕ}
variable {y : I → ℤ}
open _root_.WilliamsSSE.Paper.Oscillation
open WilliamsSSE.Paper.Forms (Fits)
variable {R : ℝ} {u v : ClassAt (A^p) i → ℝ} {j' : ClassAt (A^p) i}


theorem Input.phase_limit (h : Input A y a b) (x : Below A y i N)
    (g : Return A i p) (s : t < p) (w : Normal (inside (A^p) i) R u v j') :
    let f := phaseAt (A^p) (shifted A y t) (Subtype.val : ClassAt (A^p) i → I)
    let z := scalarSeq (A^p) (shifted A y t) Subtype.val u R
    EventuallyNonnegative f ↔ EventuallyZero f ∨ PositiveLimit z := by
  let d := Fintype.card I
  let e := Fintype.card (ClassAt (A^p) i)
  have c : e ≤ d := class_card _ _
  have V : Fits (2^parameter d a b) (parameter d a b) := le_rfl
  exact Orbit.phase_limit w (h.returned g) (positive_inside g.2.2) (h.powered g)
    (wide g.2.1 h.mat) (shifted_size (s.le.trans g.2.1) h.mat h.vec)
    V (parameter_bound c a b) (x.subsequence g.1 t)

end WilliamsSSE.Paper.Orbit
end
