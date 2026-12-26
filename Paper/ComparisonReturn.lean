import Paper.ComparisonMultiple

/-! # A vanishing interchange on each irreducible component -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
variable {I : Type} [Fintype I] [LinearOrder I] {A : Matrix I I ℕ}
  {q k m n p l : ℕ} {g : I → ℕ} {X Y Z U V W : Matrix I I ℤ}
  {B C : Matrix I I ℕ}

theorem Switch.ready (a : Switch A q Z) (h : Lag A A B C (q*k))
    (e : ints B=ints A^(q*l)*Z) : Admissible A A Z :=
  ⟨a.comm,_,B,C,_,h,e⟩

theorem Switch.known_phase (a : Switch A q Z) (h : Lag A A B C (q*k))
    (e : ints B=ints A^(q*l)*Z) (u : Under A q (ints B)) (v : Under A q (ints C))
    {p : ℕ} (s : Components.Phases g A p) (r : PrimitiveGraph (block g 0 0 (A^p)))
    (j : p ∣ q) : Realizes A A B := by
  obtain ⟨d,rfl⟩ := j
  have h' := PositiveDelay.lag_iff.mp (lag_raise (PositiveDelay.lag_iff.mpr h))
  have t : ints B=ints (A^p)^(d*l)*Z := by rw [e,ints_pow,← pow_mul,Nat.mul_assoc]
  have w := a.raise
  have f := s.returns.filtered
  have z := w.allowed f
  have b := (w.ready h' t).corner f f z 0 h' (v.raise.names f) t
  have m := (w.cell f 0).primitive r b
  exact phase_lift s s h.left (u.raise.aligned s.returns)
    ((Prescription.lift_iff (Prescription.diagonal f z t 0)).mp m)

theorem Switch.irred (a : Switch A q Z) (h : Lag A A B C (q*k))
    (e : ints B=ints A^(q*l)*Z) (u : Under A q (ints B)) (v : Under A q (ints C))
    (ra : Components.Recurrent A) (ir : Communicates A)
    (f : ∀ i, (A^q) i i≠0) (i : I) : Realizes A A B := by
  obtain ⟨p,g,r,s,t⟩ := find_phases ra ir i
  exact a.known_phase h e u v r (r.primitive ir s t) (r.dvd s s (f i))

end WilliamsSSE.Paper.Comparison
end
