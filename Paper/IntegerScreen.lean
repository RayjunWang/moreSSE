import Paper.IntegerWindow
import Paper.OrbitPolynomial

/-! # An orbit test on the original integer input, without real or complex oracles -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}
  {D : ℕ} {u : ℤ} {y' : I → ℤ}
  {B : Matrix J J ℕ} {ι : I → J} {z : J → ℤ} {L N c : ℕ}
open WilliamsSSE.Paper.Forms (Fits count oneBit twoBit)
open Williams.PositiveDelay (ints)

def residueTest (A : Matrix I I ℕ) (y : I → ℤ) (a b : ℕ) (i : I) (p t : ℕ) :=
  let d := Fintype.card I
  phaseTest (inside (A^p) i) (A^p) (shifted A y t) Subtype.val
    (width d a) (inputWidth d a b) (width d a)

def orbitTest (A : Matrix I I ℕ) (y : I → ℤ) (a b : ℕ) :=
  decide (∀ i, ∀ p : Fin (Fintype.card I+1), 0 < p.val → (A^p.val) i i ≠ 0 →
    ∀ t : Fin p.val, residueTest A y a b i p.val t.val = true)

theorem residue_test (e : Input A y' a b) (g : Return A i q) (s : t < q) :
    residueTest A y' a b i q t = true ↔ Check A y' i q t := by
  have v := wide g.2.1 e.mat
  have c := shifted_size (s.le.trans g.2.1) e.mat e.vec
  have u := positive_inside g.2.2
  constructor
  · intro j
    obtain ⟨r,w,x,k,p⟩ := normal (return_time i) u
    exact ⟨r,w,x,k,p,(phase_test p (e.returned g) u Subtype.val v c).mp j⟩
  rintro ⟨r,w,x,k,p,z⟩
  exact (phase_test p (e.returned g) u Subtype.val v c).mpr z

theorem screen (e : Input A y' a b) : orbitTest A y' a b = true ↔ Screen A y' := by
  rw [orbitTest,decide_eq_true_eq]
  constructor
  · intro g i p u t v
    exact (residue_test e u v).mp (g i ⟨p,by have := u.2.1;omega⟩ u.1 u.2.2 ⟨t,v⟩)
  intro g i p s j t
  have u : Return A i p.val := ⟨s,by omega,j⟩
  exact (residue_test e u t.isLt).mpr (g i _ u _ t.isLt)

theorem orbit_test (e : Input A y' a b) :
    orbitTest A y' a b = true ↔ ∃ t, 0 ≤ ints A ^ t *ᵥ y' :=
  (screen e).trans (orbit e).1

end WilliamsSSE.Paper.PerronTest
end
