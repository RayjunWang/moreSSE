import Paper.LocalityAvailable

/-! # Realizing individual entries and their conjugates -/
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
variable {F G : Matrix I I (Jet (N+1))} {x : Jet (N+1)}

abbrev red (N : ℕ) := (Truncation.reduce ((N+1)+(N+1)))

theorem entry {i j : I} (t : i ≠ j) (a : Van x) :
    ∃ U : Matrix I I Z, Steps N U ∧ (red N).mapMatrix U = 1 + Matrix.single i j x := by
  obtain ⟨b,h⟩ := a
  obtain ⟨q,rfl⟩ := PolynomialCase.onto _ b
  refine ⟨_,Steps.of_shear (Nat.lt_succ_self N) i j t q,?_⟩
  rw [map_add,map_one]
  refine congrArg (1 + ·) ?_
  change (Matrix.single i j _).map (red N) = _
  rw [Matrix.map_single,map_mul,map_pow,h]
  rfl

theorem off {i j : I} (t : i ≠ j) (a : Van x) : Available (Matrix.single i j x) := by
  obtain ⟨U,r,h⟩ := entry t a
  refine ⟨.single i j a,U,?_,h⟩
  have e : cm (1 : Block I) = 1 := Matrix.map_one _ (map_zero _) (map_one _)
  have o := transformed (C:=1) (D:=1) (Matrix.one_mul _) (Matrix.one_mul _)
    (by rw [e]; exact Elementary.identity) r
  rwa [e,Matrix.one_mul,Matrix.mul_one] at o

theorem rotated (l : C*D=1) (r : D*C=1) (w : StableWord (cm C))
    {i j : I} (t : i ≠ j) (a : Van x) : Available
    ((red N).mapMatrix (cm D) * Matrix.single i j x * (red N).mapMatrix (cm C)) := by
  obtain ⟨U,p,h⟩ := entry t a
  refine ⟨((Thick.single i j a).left _).right _,_,transformed l r w p,?_⟩
  change (red N).mapMatrix _ = _
  rw [map_mul,map_mul,h,Matrix.mul_add,Matrix.mul_one,Matrix.add_mul,← map_mul,
    const_mul r,map_one]

end WilliamsSSE.Paper.Locality
end
