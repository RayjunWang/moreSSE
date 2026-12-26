import Paper.CharacterMap

/-!
# The corrected charge is independent of the signed representative
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CharacterAlgorithm
open Primrec Williams.StationaryTriangles Williams.PositiveDelay
open WilliamsSSE.Signed WilliamsSSE.Characters
variable {α : Type} [Primcodable α]

open Stationary
variable {m n N : ℕ} {A : Mat m m} {B : Mat n n}
  {F : D B →ₗ[ℤ] D A} {v : SG.Vector N}

theorem independent (i : Fin N) {X : ZMat m n} {a : ℕ} {c : ZMod (i.val+1)}
    (h : Describes F X a) (w : Chain (rule i.val) (ints A) (ints B) X c)
    (q : VectorOf N F v) :
    c - a • unitCharge A i.val = project i v := by
  obtain ⟨Y,b,u,s,t,rfl⟩ := q
  obtain ⟨l,r,e,d⟩ := (h.eq_iff s).mp rfl
  have p := (projected_power A i l).join w
  rw [d] at p
  have z := WilliamsSSE.Signed.unique p ((projected_power A i r).join (projected i t))
  rw [map_sub, map_nsmul, project_time]
  let τ := unitCharge A i.val
  calc
    c - a • τ = l • τ + c - (a+l) • τ := by rw [add_smul]; abel
    _ = r • τ + project i u - (b+r) • τ := by rw [e]; exact congrArg (· - _) z
    _ = project i u - b • τ := by rw [add_smul]; abel

theorem correct {p : Presentation} {g : D (src p) ≃ₗ[ℤ] D (dst p)}
    (h : Describes g.symm.toLinearMap (left p) (level p)) (q : Forward.WordValue N g v)
    (i : Fin N) {y : Guess} (s : Candidate (p,i.val) y) :
    answer ((p,i.val),y) = (v i).val := by
  obtain ⟨e,w⟩ := s
  dsimp only at e w
  rw [e] at w
  have a := independent i (h.raise y.1) w q
  exact (adjust_eq i.val y.2.1 (level p + y.1) (unitCharge (src p) i.val)).trans
    (congrArg ZMod.val a)

end WilliamsSSE.Paper.CharacterAlgorithm
end
