import Paper.ShortLocate

/-!
# The base vertices retain their original edge numbers
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ShortEdges
open Williams Williams.Components WilliamsSSE.Bridge WilliamsSSE.Signed WilliamsSSE.Paper
open Matrix Polynomial Periods Decoration
open scoped Fin.CommRing Fin.NatCast
variable {m n l d : ℕ} {A : Mat m m} {B : Mat n n} {g : Fin m → Fin n}
open Williams.PositiveDelay WilliamsSSE.Delay WilliamsSSE.Bridge
open Williams.Rounding.Hub Williams.Subdivision WilliamsSSE.Paper.Transport
variable {H : ℕ} {o : Fin l ≃ Site H (Fin n)} {P : Matrix (Fin n) (Fin n) Z}
  {D : Mat l l} {M : Type} [AddCommGroup M] [Module Z M] {u : Fin n → M}

namespace PrivateGraph

theorem first (e : Fin m ≃ Vertex H P) (o : Fin l ≃ Site H (Fin n)) (x : Fin l)
    (h : depth o x ≤ 0) : ∃! i, locate e o i = x := by
  have z : height (o x) = 0 := by unfold depth at h; omega
  let b : Vertex H P := .inl (o x).2
  have eq : site b = o x := by
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change -(0:ℤ) = height (o x)
    exact neg_zero.trans z.symm
  refine ⟨e.symm b,by simp [locate,eq],?_⟩
  intro i y
  apply e.injective
  rw [Equiv.apply_symm_apply]
  have t : site (e i) = site b := (o.symm_apply_eq.mp y).trans eq.symm
  obtain ⟨u,w⟩ := (same_site _ _).mp t
  rcases s : e i with j|v
  · rw [s] at w
    exact congrArg Sum.inl w
  rw [s] at u
  simp [pos,b] at u

theorem unchanged (e : Fin m ≃ Vertex H P) (o : Fin l ≃ Site H (Fin n)) (i j : Fin m)
    (u : ℕ) (h : depth o (locate e o i) ≤ 0) : digit e i j u = u := by
  simp [depth,locate,site,height] at h
  unfold digit
  rcases s : e i with k|v
  · rfl
  rw [s] at h
  simp [pos] at h

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
