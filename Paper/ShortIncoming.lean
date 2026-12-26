import Paper.ShortMiddle

/-!
# Unique lifts of all incoming arrows after changing the target index
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
variable {t : ℕ} {C : Mat l l} {r : Fin l → ℕ}
variable (a : Cover A C r t) (v : Layer a.loc r t n)

namespace Cover

theorem incoming (o : Ordered C r) :
    Rows a.loc Always (a.middle v) (C.submatrix id v.p) (a.ticket v) where
  land i j u _ h := by
    change _ < C (a.loc i) (v.p j)
    by_cases f : r (v.p j) ≠ t+1
    · rw [(a.present v i j f).1] at h
      rw [(a.present v i j f).2,← v.original_site j f]
      exact a.numbered.land _ _ _ trivial h
    obtain ⟨e,w⟩ := a.new_column v i j (not_not.mp f)
    rwa [w,← e]
  once i k j u b _ _ hu hb e y := by
    by_cases f : r (v.p j) ≠ t+1
    · obtain ⟨p,z⟩ := a.present v i j f
      obtain ⟨q,w⟩ := a.present v k j f
      rw [p] at hu
      rw [q] at hb
      rw [z,w] at y
      exact a.numbered.once _ _ _ _ _ trivial trivial hu hb e y
    have h := not_not.mp f
    obtain ⟨p,z⟩ := a.new_column v i j h
    rw [p] at hu
    rw [z,(a.new_column v k j h).2] at y
    have u₁ := o _ _ (Nat.zero_lt_of_lt hu) (by omega)
    exact ⟨(a.first (a.loc k) (by rw [← e]; omega)).unique e rfl,y⟩
  reach x j u hu := by
    change u < C x (v.p j) at hu
    by_cases f : r (v.p j) ≠ t+1
    · rw [← v.original_site j f] at hu
      obtain ⟨i,b,s,w,q,y⟩ := a.numbered.reach x (v.old j f) u hu
      obtain ⟨e,z⟩ := a.present v i j f
      exact ⟨i,b,s,w,e.symm ▸ q,(z b).trans y⟩
    have h := not_not.mp f
    have u₁ := o _ _ (Nat.zero_lt_of_lt hu) (by omega)
    obtain ⟨i,w⟩ := (a.first x (by omega)).exists
    obtain ⟨e,z⟩ := a.new_column v i j h
    exact ⟨i,u,trivial,w,by rwa [e,w],z u⟩

end Cover

end WilliamsSSE.Paper.ShortEdges
end
