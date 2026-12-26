import Paper.ShortCriterion

/-!
# Composition and vanishing on the actual periodic subsystems
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy
open WilliamsSSE.Periods
open WilliamsSSE.Signed (Mat)
open WilliamsSSE.Orbits Stationary Decoration
variable {m n r k N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r} {F : Mat k k}
  {g : D A ≃ₗ[ℤ] D B} {f : D B ≃ₗ[ℤ] D C} {b : D C ≃ₗ[ℤ] D F}
  {p : ShortMap N A B} {q : ShortMap N B C} {w : ShortMap N C F}

theorem delta_comp (h : 0 < N) (s : StationaryIso g) (t : StationaryIso f)
    (p : ShortMap N A B) (q : ShortMap N B C) :
    Forward.delta h (t.join s) (p.thenMap q).tables =
    Forward.delta h s p.tables + Forward.delta h t q.tables := by
  rw [Forward.inverse,Forward.inverse h s,Forward.inverse h t,ShortMap.tables_comp]
  change -Obstruction.delta h ((Forward.back s).join (Forward.back t))
    (fun i => (p.tables i).comp (q.tables i)) = _
  rw [Obstruction.compose h (Forward.back s) (Forward.back t) p.tables q.tables,neg_add]

theorem prescribed_zero (h : 0 < N) (s : StationaryIso g)
    (a : Prescribed g.symm p) :
    Forward.delta h s p.tables = 0 ∧ Forward.omegaClass h s = 0 := by
  have e : Forward.delta h s p.tables = 0 := by
    rw [Forward.inverse,neg_eq_zero,Obstruction.exact]
    obtain ⟨i,P,u,t,r,b⟩ := (prescribed_iff _ _).mp a
    rw [← b]
    exact vector_unique (vector_spec N (Forward.back s)) (t.vector N r)
  refine ⟨e,?_⟩
  rw [← Forward.quotient h s p.tables,e]
  rfl

theorem delta_transport (h : 0 < N) (s : StationaryIso g) (t : StationaryIso f)
    (u : StationaryIso b) (a : Prescribed g.symm p) (q : ShortMap N B C)
    (c : Prescribed b.symm w) :
    Forward.delta h (u.join (t.join s)) ((p.thenMap q).thenMap w).tables =
      Forward.delta h t q.tables := by
  rw [delta_comp h (t.join s) u (p.thenMap q) w,delta_comp h s t p q,(prescribed_zero h s a).1,
    (prescribed_zero h u c).1,zero_add,add_zero]

end WilliamsSSE.Paper.Conjugacy
end
