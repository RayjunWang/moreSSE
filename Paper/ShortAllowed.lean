import Paper.ShortLast

/-!
# Incoming names in source and time coordinates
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

def Allowed (z : Site H (Fin n)) : Vertex H P → ℕ → Prop
  | .inl j, b => height z ≤ 0 ∧ b < count P (-height z).toNat z.2 j
  | .inr v, b => z = site (prev v) ∧ b = 0

theorem last_lift (z : Site H (Fin n)) (j : Fin n) (b : ℕ)
    (s : height z ≤ 0) (h : b < count P (-height z).toNat z.2 j) :
    ∃ (x : Vertex H P) (u : ℕ), site x = z ∧ u < weight x (.inl j) ∧
      key x (.inl j) u = b := by
  by_cases y : height z = 0
  · rw [y] at h
    refine ⟨.inl z.2,b,?_,h,rfl⟩
    refine Prod.ext ?_ rfl
    apply Subtype.ext
    change -(0:ℤ) = height z
    exact neg_zero.trans y.symm
  have q : -(H:ℤ) ≤ height z := z.1.property.1
  let p : Fin (H+1) := ⟨(-height z).toNat,by omega⟩
  have f : 0 < p.val := by dsimp [p]; omega
  let a : Edge H P := ⟨((z.2,j),p),⟨b,h⟩⟩
  let v : Interior H P := ⟨a,⟨p.val-1,by change _ < p.val; omega⟩⟩
  refine ⟨.inr v,0,?_,?_,rfl⟩
  · refine Prod.ext ?_ rfl
    apply Subtype.ext
    change -((p.val-1+1 : ℕ) : ℤ) = height z
    dsimp [p]
    omega
  · refine (finish _ _ _).mpr ⟨?_,rfl,rfl⟩
    exact Nat.sub_add_cancel f

end PrivateGraph

end WilliamsSSE.Paper.ShortEdges
end
