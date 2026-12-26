import Paper.FrameEquations

/-! # Uniform bounds on rational frames at internal graph vertices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}
variable {R : Type} [CommRing R] {s : ℕ}

def matrixBits (s r t : ℕ) := choiceBits (s*(r*r)) (r*r) r (t+1)
def denominatorBits (s r t : ℕ) := (r+matrixBits s r t)*r

theorem small_map {A B : Fin s → Z r r} (u : ∀ i, Small t (A i)) (v : ∀ i, Small t (B i))
    (X : Mat r) (d : X.det ≠ 0) (e : ∀ i, lift (A i) * X = X * lift (B i)) :
    ∃ F : Z r r, (∀ i, A i*F=F*B i) ∧ F.det ≠ 0 ∧ Small (matrixBits s r t) F := by
  have p : lift (system A B) *ᵥ packMatrix X=0 := by
    rw [system_lift,solutions,unpack_pack]
    exact e
  have a : (asMatrix r (packMatrix X)).det ≠ 0 := by
    change (unpack r (packMatrix X)).det ≠ 0
    rwa [unpack_pack]
  obtain ⟨z,l,b,c⟩ := integral_point (asMatrix r) (system_bound u v) _ p a
  refine ⟨unpack r z,(solutions A B z).mp l,?_,fun i j => c _⟩
  change (lift (unpack r z)).det ≠ 0 at b
  rw [lift_det] at b
  exact_mod_cast b

theorem small_pair {A B : Fin s → Z r r} (u : ∀ i, Small t (A i)) (v : ∀ i, Small t (B i))
    (X : Mat r) (d : X.det ≠ 0) (e : ∀ i, lift (A i) * X = X * lift (B i)) :
    ∃ (F P : Z r r) (δ : ℤ), (∀ i, A i*F=F*B i) ∧ δ ≠ 0 ∧ F*P=δ • 1 ∧ P*F=δ • 1 ∧
      Small (matrixBits s r t) F ∧ Small (denominatorBits s r t) P ∧
      δ.natAbs ≤ 2^denominatorBits s r t := by
  obtain ⟨F,g,w,p⟩ := small_map u v X d e
  exact ⟨F,F.adjugate,F.det,g,w,Matrix.mul_adjugate _,Matrix.adjugate_mul _,
    p,adj_size p le_rfl,det_size p le_rfl⟩

end WilliamsSSE.Paper.Frames
end
