import Paper.ShortCompressed

/-!
# A row partition for one collapse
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

theorem factor (o : Ordered C r) :
    Rows v.g Always (a.middle v) (a.compressed v) (a.localKey v) where
  land i j u _ h := by
    unfold localKey
    split
    next e =>
      rw [(a.small v _ j e).1,v.through]
      exact (a.incoming v o).land i j u trivial h
    next e => rwa [(a.deep v _ j e).1]
  once i k j u b _ _ hu hb e y := by
    have p : a.loc i = a.loc k := by rw [← v.through,e,v.through]
    have w : a.ticket v i j u = a.ticket v k j b := by
      rw [← a.decode v i,← a.decode v k,e,y]
    exact (a.incoming v o).once i k j u b trivial trivial hu hb p w
  reach x j u hu := by
    by_cases s : r (v.p x) ≤ t+1
    · rw [(a.small v _ j s).1] at hu
      obtain ⟨i,b,z,p,k,h⟩ := (a.incoming v o).reach (v.p x) j u hu
      have g : v.g i = x := (v.first _ s).unique ((v.through i).trans p) rfl
      exact ⟨i,b,z,g,k,by rw [localKey,g,if_pos s,h]⟩
    have d : r (v.p x) ≠ t+1 := by omega
    rw [(a.large v _ j s).1] at hu
    exact ⟨v.old x d,u,trivial,v.restore _ _,hu,by rw [localKey,v.restore,if_neg s]⟩

theorem copies (o : Ordered C r) : Copies v.g Always A (a.middle v) := by
  intro i j u
  rw [(a.at_old v o i j).1]
  exact ⟨fun h => ⟨trivial,h⟩,fun h => h.2⟩

end Cover

end WilliamsSSE.Paper.ShortEdges
end
