import Paper.OrbitVanishTail
import Paper.OrbitConvert

/-! # The eventual-zero branch on a selected set of coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Orbit
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron Williams.PositiveDelay
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {P : Matrix J J ℕ} {A : Matrix I I ℕ} {w x : J → ℝ} {r : ℝ} {m n q k N : ℕ}
  {ι : J → I} {y : I → ℤ} {j : J} {z : ℂ}

def EventuallyZero (v : ℕ → J → ℝ) := ∃ n, ∀ i ≥ n, v i = 0
def ZeroWindow (v : ℕ → J → ℝ) (d : ℕ) := ∀ i, d ≤ i → i < 2*d → v i = 0

omit [Fintype J] [DecidableEq J] in
theorem zero_criterion {v : ℕ → J → ℝ} {d : ℕ}
    (p : ∀ j, ∃ l : List ℂ, l.length=d ∧ Kills l (fun i => (v i j:ℂ))) :
    (EventuallyZero v ↔ ZeroWindow v d) ∧
      (ZeroWindow v d → ∀ i ≥ d, v i = 0) := by
  have g (e : ZeroWindow v d) (i : ℕ) (w : d ≤ i) : v i = 0 := by
    funext j
    obtain ⟨l,h,t⟩ := p j
    have q := t.finite d (fun n u b => by rw [e n u (by omega)]; simp) i w
    simpa using q
  refine ⟨⟨?_,fun a => ⟨d,g a⟩⟩,g⟩
  rintro ⟨n,t⟩ i b _
  funext j
  obtain ⟨l,h,s⟩ := p j
  have q := s.zero_after ⟨n,fun u w => by simp [t u w]⟩ i (by omega)
  simpa using q

theorem column_killed (A : Matrix I I ℕ) (y : I → ℤ) (j : I) :
    ∃ l : List ℂ, l.length = Fintype.card I ∧ Kills l (fun i => (iterateColumn A y i j:ℂ)) := by
  refine ⟨normalized 1 (eigenlist (liftInt (ints A))),by rw [normalized,List.length_map,degree],?_⟩
  have e : (fun i => (iterateColumn A y i j:ℂ)) =
      observed 1 (liftInt (ints A)) (Pi.single j 1) (arg y) := by
    funext i
    rw [observed,single_dotProduct,lifted_vector]
    simp
  rw [e]
  exact cayley 1 (liftInt (ints A)) (Pi.single j 1) (arg y)

omit [Fintype J] [DecidableEq J] in
theorem zeros (A : Matrix I I ℕ) (y : I → ℤ) (ι : J → I) :
    (EventuallyZero (phaseAt A y ι) ↔ ZeroWindow (phaseAt A y ι) (Fintype.card I)) ∧
    (ZeroWindow (phaseAt A y ι) (Fintype.card I) →
      ∀ i ≥ Fintype.card I, phaseAt A y ι i = 0) :=
  zero_criterion (fun j => column_killed A y (ι j))

end WilliamsSSE.Paper.Orbit
end
