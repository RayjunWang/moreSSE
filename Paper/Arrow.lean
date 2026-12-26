import Paper.Observed

/-! # Stationary generators and the induced periodic arrow -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Williams.Restriction.Truncation Matrix
open Williams.PositiveDelay WilliamsSSE.Bridge
open Action Subdivision Rounding.Hub Polynomial
variable {I J K M Λ : Type} {k n m r N : ℕ} [AddCommGroup M] [Module Z M]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {C : Matrix K K ℕ}
  {g : I → M} {f : J → M} {x : K → M}
  {α : Fin m ≃ I} {β : Fin n ≃ J} {γ : Fin r ≃ K}
  {u : Periods.Moves (number A α) (number B β)} {v : Periods.Moves (number B β) (number C γ)}
variable [Fintype I] [Fintype J] [Fintype K]

def Arrow (A : Matrix I I ℕ) (B : Matrix J J ℕ) (g : I → M) (f : J → M)
    (α : Fin m ≃ I) (β : Fin n ≃ J) (u : Periods.Moves (number A α) (number B β)) :=
  ∃ (k : ℕ) (P : Matrix I J ℕ), Actual A B α β k P u ∧
    (X:Z)^k • Marks.cols g (cm (ints P)) = f

theorem Arrow.route (p : Arrow A B g f α β u) : Route A B g f := by
  obtain ⟨k,P,w,t⟩ := p
  exact ⟨k,P,w.word,t⟩

omit [Fintype K] in
theorem Arrow.join (p : Arrow A B g f α β u) (q : Arrow B C f x β γ v) :
    Arrow A C g x α γ (Periods.thenMove u v) := by
  obtain ⟨a,U,w,rfl⟩ := p
  obtain ⟨b,V,z,rfl⟩ := q
  refine ⟨_,_,w.join z,?_⟩
  rw [ints_mul,cm_mul,cols_mul,Nat.add_comm a b,pow_add,mul_smul,cols_scaled]

theorem Arrow.symm [DecidableEq I] (p : Arrow A B g f α β u)
    (d : Model (turn (ints A)) g) : Arrow B A f g β α (inverse u) := by
  classical
  obtain ⟨a,U,w,rfl⟩ := p
  obtain ⟨b,V,z,h⟩ := w.back
  obtain ⟨k,P,l,_⟩ := Actions.inverse_word w.word
  have y : A^k * (U * (B^a*V)) = A^(b+a+k) := by
    rw [(w.word.join z.word).comm_pow,← l.first,Matrix.mul_assoc,
      Matrix.mul_assoc (B^a),← Matrix.mul_assoc V,h,← Matrix.mul_assoc (B^a),← pow_add,
      ← Matrix.mul_assoc U,← w.word.comm_pow,Matrix.mul_assoc,l.first,← pow_add,Nat.add_comm b a]
  refine ⟨b,_,z,?_⟩
  rw [cols_scaled,← cols_mul,← cm_mul,← ints_mul,smul_smul,← pow_add,
    ← d.later _ _ k,← ints_pow,← ints_mul,y,ints_pow,d.time]

theorem from_route (p : Route A B g f) (α : Fin m ≃ I) (β : Fin n ≃ J) :
    ∃ u, Arrow A B g f α β u := by
  obtain ⟨a,P,w,z⟩ := p
  obtain ⟨u,h⟩ := realize_word (Components.word_equiv w α β) a
  exact ⟨u,a,P,h,z⟩

end WilliamsSSE.Paper.Decoration
end
