import Paper.EdgeEncoding

/-!
# Queries of dimensions, indices and individual cells
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.EdgeCoordinate
open Primrec Machine
open WilliamsSSE.Signed (Digits)

theorem rows : Can view m :=
  (Can.tag (Γ := view)).left.congr (fun x => by simp [view, tag])

theorem cols : Can view n :=
  (Can.tag (Γ := view)).right.left.congr (fun x => by simp [view, tag])

theorem coord : Can view j :=
  (Can.tag (Γ := view)).right.right.congr (fun x => by simp [view, tag])

theorem period : Can view width := coord.add (Can.lit 1)

theorem short : Short view width := by
  refine Short.iff.mpr ⟨Polynomial.X, fun x => ?_⟩
  rw [Polynomial.eval_X]
  change width x ≤ size x
  unfold size
  omega

theorem get {Y : Type} {Δ : View Y} (v : Query Δ view) (k : ℕ)
    {i : Y → ℕ} (hi : Can Δ i) :
    Can Δ (fun y => ((cells (v y)).getD k []).getD (i y) 0) := by
  refine Can.ask v.layers ((Can.lit k).pair hi)
    ((Small.identity.pull v).mono (fun y => smallCell _ _ _)) ?_
  intro y
  rw [v.scope]
  exact ⟨_, [], rfl, by simp [tape]⟩

theorem matrix {a b : Input → ℕ} (hb : Can view b) (k l : ℕ)
    {d : Input → Digits} (p : ∀ x, d x = ((cells x).getD k [], (cells x).getD l [])) :
    Entries view (fun x => WilliamsSSE.Signed.read (a x) (b x) (d x)) := by
  intro Y Δ v i j hi hj
  have addr := (Can.mul hi (hb.pull v)).add hj
  have pos := Machine.Signed.natural (get v k addr).read
  have neg := Machine.Signed.natural (get v l addr).read
  simp only [p]
  exact pos.sub neg

end WilliamsSSE.Paper.EdgeCoordinate
end
