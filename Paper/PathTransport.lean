import Paper.PathCharacters

/-!
# Transport of the quotient using equality of the periodic subgroups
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

def identify (h : 0 < N) (s : StationaryIso g) :
    Obstruction.Values h A →+ Obstruction.Values h B :=
  QuotientAddGroup.map _ _ (AddMonoidHom.id _) (by
    intro x hx
    change x ∈ Obstruction.periodic h B
    rw [Obstruction.common h s]
    exact hx)

theorem identify_mk (h : 0 < N) (s : StationaryIso g) (x : Obstruction.Kernel h) :
    identify h s (QuotientAddGroup.mk x) = QuotientAddGroup.mk x := by
  rw [identify,QuotientAddGroup.map_mk]
  rfl

theorem identify_inverse (h : 0 < N) (s : StationaryIso g) (x : Obstruction.Values h A) :
    identify h (Forward.back s) (identify h s x) = x := by
  obtain ⟨x,rfl⟩ := QuotientAddGroup.mk'_surjective (Obstruction.periodic h A) x
  rfl

theorem omega_comp (h : 0 < N) (s : StationaryIso g) (t : StationaryIso f) :
    Forward.omegaClass h (t.join s) =
      Forward.omegaClass h t + identify h t (Forward.omegaClass h s) := by
  unfold Forward.omegaClass
  rw [Obstruction.add h t s]
  rfl

theorem omega_transport (h : 0 < N) (s : StationaryIso g) (t : StationaryIso f)
    (u : StationaryIso b) (a : Prescribed g.symm p) (c : Prescribed b.symm w) :
    Forward.omegaClass h (u.join (t.join s)) = identify h u (Forward.omegaClass h t) := by
  rw [omega_comp h (t.join s) u,omega_comp h s t,(prescribed_zero h s a).2,
    (prescribed_zero h u c).2,map_zero,add_zero,zero_add]

end WilliamsSSE.Paper.Conjugacy
end
