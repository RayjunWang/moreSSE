import Paper.ClearingActions

/-! # Every sufficiently late clearing is a signed lag pair -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Clearing
open Williams.PositiveDelay Williams.Components Matrix
variable {I J P : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {A : Matrix I I ℕ} {B : Matrix J J ℕ} {U : Matrix I J ℕ} {V : Matrix J I ℕ}
  {C : Matrix I I ℤ} {D : Matrix J J ℤ} {Z : Matrix I J ℤ} {Y : Matrix J I ℤ}
  {q k n m a b d : ℕ}
variable [PartialOrder P] {r : I → P} {s : J → P}
  {E : Type} [Fintype E] {l : E → P}
  {π : Matrix I I ℚ} {ρ : Matrix J J ℚ}
  {X : Matrix I J ℚ} {W : Matrix J I ℚ}
  {x : I → ℚ}

def Cut (I J : Type) [Fintype I] [Fintype J] (q a b : ℕ) : Prop :=
  max (StableOrder.length I) (StableOrder.length J) ≤ q*(a+b)

theorem Iso.equations (u : Base A r q π) (v : Base B s q ρ)
    (f : Iso A B r s q π ρ X W) (l : Reads B q a X Z) (t : Reads A q b W Y)
    (h : Cut I J q a b) : Linear.Pair A B r s q Z Y (a+b) := by
  have i := (max_le_iff.mp h).1
  have j := (max_le_iff.mp h).2
  refine ⟨⟨l.comm f.forward,t.comm f.reverse,l.product u f t i,?_⟩,
    l.support u v f.forward,t.support v u f.reverse⟩
  rw [Nat.add_comm]
  exact t.product v f.swap l (by rwa [Nat.add_comm])

theorem Iso.clears (u : Base A r q π) (v : Base B s q ρ)
    (f : Iso A B r s q π ρ X W) :
    ∃ N, ∀ a ≥ N, ∀ b ≥ N, ∃ Z Y, Reads B q a X Z ∧ Reads A q b W Y ∧
      Cut I J q a b ∧ Linear.Pair A B r s q Z Y (a+b) := by
  obtain ⟨m,h⟩ := f.forward.whole u
  obtain ⟨n,e⟩ := f.reverse.whole v
  refine ⟨max (max m n) (max (StableOrder.length I) (StableOrder.length J)),?_⟩
  intro a ha b hb
  obtain ⟨Z,hZ⟩ := h a (by omega)
  obtain ⟨Y,hY⟩ := e b (by omega)
  have c : Cut I J q a b := le_trans (by omega) (Nat.le_mul_of_pos_left (a+b) u.order)
  exact ⟨Z,Y,hZ,hY,c,f.equations u v hZ hY c⟩

def Nonnegative (A : Matrix I I ℕ) (B : Matrix J J ℕ)
    (q : ℕ) (X : Matrix I J ℚ) (W : Matrix J I ℚ) (a b : ℕ) : Prop :=
  ∃ U V, Reads B q a X (ints U) ∧ Reads A q b W (ints V) ∧ Lag A B U V (q*(a+b))

end WilliamsSSE.Paper.Clearing
end
