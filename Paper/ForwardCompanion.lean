import Paper.ForwardMixing
import Paper.LocalityRead

/-! # The relative value is minus the signed word in the symbol basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Forward
open Williams Williams.PositiveDelay Williams.StationaryTriangles Williams.Components
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Bridge Matrix Polynomial
open WilliamsSSE.Signed (Mat)
open Orbits Periods Transport Locality
variable {M : Type} [AddCommGroup M] [Module Z M]
  {m d n N k K : ℕ} {E : Mat m m} {J : Mat d d}
  {P Q : Matrix (Fin n) (Fin n) Z} {a b : Fin n → M} {e : Fin n ↪ ℕ}
  {a₀ : Fin m → M} {b₀ : Fin d → M} {π : Plan.Match N E J}
  {H l : ℕ} {v w : SG.Vector N}

theorem minus_symbols (h : 0 < N) (z : SG.Vector N) :
    -symbols h z = Obstruction.read h z := by
  rw [symbols,map_neg,neg_neg]

theorem endpoint (h : 0 < N) (r : Model P a) (s : Model Q b)
    (g : Agree N P Q) (j : Lifts e N P Q a b)
    (u : Delay.Fits H P) (t : Delay.Fits H Q)
    (o : Fin l ≃ Delay.Site H (Fin n)) :
    comparisonValue h j = -symbols h (Stack.toll N o P Q a b) := by
  rw [minus_symbols]
  exact congrArg Additive.ofMul (Subtype.ext (fitted h r s g j u t o).symm)

theorem endpoint_word (h : 0 < N) (r : Model P a) (s : Model Q b)
    (g : Agree N P Q) (j : Lifts e N P Q a b)
    (u : Delay.Fits H P) (t : Delay.Fits H Q)
    (o : Fin l ≃ Delay.Site H (Fin n))
    (y : Charge (SG.rule N) ((Delay.companion H P).submatrix o o)
      ((Delay.companion H Q).submatrix o o) (Delay.labels H a ∘ o) (Delay.labels H b ∘ o) w) :
    comparisonValue h j = -symbols h w := by
  rw [endpoint h r s g j u t o,Stack.toll,y.price_eq (Calm.numbered (Delay.model u r) o)]

theorem aligned (h : 0 < N) (p : Access E a₀ P a) (q : Access J b₀ Q b)
    {g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q} {t : N < K}
    (u : Delay.Fits H P) (v : Delay.Fits H Q)
    (y : AtHeight E J a₀ b₀ P Q a b g t (fun i => (π i).symm) H)
    (j : Lifts e N P Q a b) :
    comparisonValue h j = delta h (stationary q.start p.start) π :=
  single_height h p q u v y j

end WilliamsSSE.Paper.Forward
end
