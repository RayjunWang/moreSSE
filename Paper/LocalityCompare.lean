import Paper.LocalityShift
import Paper.ComparisonPad

/-! # The comparison for precisely the degrees below the cutoff -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}

theorem exact_level (hn : 0 < N) (c : layer P 0 = 1) (d : layer Q 0 = 1)
    (r : Model P a) (s : Model Q b) (h : Agree N P Q) (t : Lifts e N P Q a b) :
    ∀ᶠ H : ℕ in atTop, ∀ {m : ℕ} (o : Fin m ≃ Site H I),
      (Layers.encode hn (Stack.toll N o P Q a b)).val = t.relative hn := by
  have det : P.det = Q.det := by
    have y := congrArg Matrix.det t.eqn
    rwa [Matrix.det_mul, Matrix.det_mul,t.det,t.det',one_mul,mul_one] at y
  obtain ⟨U,q,eq⟩ := improve d h det
  obtain ⟨V,l,v⟩ := q.inv
  obtain ⟨p,down⟩ := shifted hn (show N ≤ (N+1)+(N+1) by omega) t c q v eq
  have m := s.row v l
  have w := Layers.compare_any hn (Nat.lt_succ_self N) c (aug_mul q.initial d) r m p
  have g : Marks.cols (Marks.cols b V) U = b := by rw [← Bridge.cols_mul,v,Bridge.cols_id]
  have f := q.rows (a:=Marks.cols b V) d (g.symm ▸ s)
  rw [g] at f
  obtain ⟨i,y⟩ := fits c
  filter_upwards [w,f,eventually_ge_atTop i] with H z j u
  intro m o
  refine Eq.trans ?_ ((z o).trans down)
  unfold Stack.toll
  rw [Bridge.price_add _ (numbered (Delay.model (y.mono u) r) o)
    (numbered j.src o) (numbered j.dst o),j.free,add_zero]

end WilliamsSSE.Paper.Locality
end
