import Paper.LocalityHeight
import Paper.LocalityMatched

/-! # Reading the relative comparison at every fitted height -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.PositiveDelay Williams.StationaryTriangles Williams.Components
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Bridge Matrix Polynomial Filter
open WilliamsSSE.Signed (Mat)
open Orbits Periods Transport Layers
variable {M : Type} [AddCommGroup M] [Module Z M]
  {m d n N k K : ℕ} {E : Mat m m} {J : Mat d d}
  {P Q : Matrix (Fin n) (Fin n) Z} {a b : Fin n → M} {e : Fin n ↪ ℕ}
  {a₀ : Fin m → M} {b₀ : Fin d → M} {π : Plan.Match N J E}

theorem fitted (h : 0 < N) (r : Model P a) (s : Model Q b)
    (g : Agree N P Q) (j : Lifts e N P Q a b)
    {H : ℕ} (u : Delay.Fits H P) (v : Delay.Fits H Q)
    {l : ℕ} (o : Fin l ≃ Delay.Site H (Fin n)) :
    (encode h (Stack.toll N o P Q a b)).val = j.relative h := by
  obtain ⟨L,c,w⟩ := ((exact_level h u.1 v.1 r s g j).and
    (eventually_gt_atTop H)).exists
  let p := (Fintype.equivFin (Delay.Site L (Fin n))).symm
  rw [extend_height u v r s g o w p]
  exact c p

/-- A single identification at a fitted height suffices. There is
no dependence on an unspecified asymptotic threshold. -/
theorem single_height (h : 0 < N) (p : Access E a₀ P a) (q : Access J b₀ Q b)
    {g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q} {t : N < K}
    {H : ℕ} (u : Delay.Fits H P) (v : Delay.Fits H Q)
    (l : AtHeight E J a₀ b₀ P Q a b g t π H)
    (j : Lifts e N P Q a b) :
    comparisonValue h j = Obstruction.delta h (stationary q.start p.start) π := by
  obtain ⟨z,f⟩ := (Obstruction.read h).surjective (comparisonValue h j)
  rw [← f,← delta_read p.start q.start]
  obtain ⟨w,k⟩ := path_exists h p.start q.start
  rw [delta_inverse k,add_comm]
  apply l.telescope p.start q.start
  intro m o
  have d := fitted h p.model q.model (agree_of g t) j u v o
  exact (encode_bijective h).1 (Subtype.ext (d.trans
    (congrArg (fun x : Obstruction.Kernel h => x.toMul.val) f.symm)))

end WilliamsSSE.Paper.Locality
end
