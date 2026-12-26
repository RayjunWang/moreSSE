import Paper.LocalityCompare
import Paper.TransportDelta

/-! # Signed paths between two generating lists for a common module -/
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

theorem path_exists (h : 0 < N) (p : Model (Bridge.turn (ints E)) a₀)
    (q : Model (Bridge.turn (ints J)) b₀) :
    ∃ w, Path h M (ints E) (ints J) a₀ b₀ w
      (Bridge.price (SG.rule N) (ints E) (ints J) a₀ b₀) := by
  obtain ⟨k,U,c,r⟩ := charged (SG.rule N) p q
  obtain ⟨v,f⟩ := Path.chain h c p
  obtain ⟨w,z⟩ := Path.chain h (tick_power (SG.rule N) _ k) q
  have g : Marks.cols b₀ (cm (ints J ^ k)) = Marks.cols a₀ (cm U) := by
    funext i
    apply q.cancel k
    exact congrFun ((q.time k).trans r.symm) i
  rw [g] at z
  have s := f.join z.inv
  rw [← s.sg] at s
  exact ⟨_,s⟩

theorem agree_of (g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q) (t : N < K) :
    Agree N P Q := by
  have y (R : Matrix (Fin n) (Fin n) Z) :
      (reduce (N+1)).mapMatrix R = (downgrade t).mapMatrix ((reduce K).mapMatrix R) :=
    Matrix.ext fun i j => (downgrade_reduce t (R i j)).symm
  rw [agree_iff,y P,y Q,g]

theorem at_level (h : 0 < N) (p : Access E a₀ P a) (q : Access J b₀ Q b)
    {g : (reduce K).mapMatrix P=(reduce K).mapMatrix Q} {t : N < K}
    (l : ∃ᶠ H in atTop, AtHeight E J a₀ b₀ P Q a b g t π H)
    (j : Lifts e N P Q a b) (z : SG.Vector N) :
    j.relative h = (encode h z).val ↔ Delta h J E b₀ a₀ π z := by
  obtain ⟨v,f⟩ := path_exists h p.start q.start
  rw [delta_inverse f,add_comm]
  obtain ⟨H,x,d⟩ := l.and_eventually (exact_level h p.aug q.aug p.model q.model
    (agree_of g t) j) |>.exists
  constructor
  · intro y
    apply x.telescope p.start q.start
    intro l o
    exact (encode_bijective h).1 (Subtype.ext ((d o).trans y))
  intro y
  let o := (Fintype.equivFin (Delay.Site H (Fin n))).symm
  have k := x.telescope (v:=Stack.toll N o P Q a b) p.start q.start
    (fun u => (encode_bijective h).1 (Subtype.ext ((d u).trans (d o).symm)))
  rw [← d o,k,← y]

end WilliamsSSE.Paper.Locality
end
