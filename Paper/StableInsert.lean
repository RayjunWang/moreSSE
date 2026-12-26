import Paper.StablePositive

/-! # A nonnegative pair represented inside the two-object order -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.StableOrder
open Module WilliamsSSE.Order
variable {E F : Type} [Ring E] [Ring F] {Λ : Subring E}
  {P Q t u x y : E} {m n k j q : ℕ}
open Matrix Williams.PositiveDelay WilliamsSSE.Filtered
variable {J K Z : Type} [Fintype J] [DecidableEq J] [Fintype K] [DecidableEq K]
  [PartialOrder Z] {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l : J → Z} {r : K → Z}
  {a : Linear.Frame A l q} {b : Linear.Frame D r q}
  {X : Matrix J K ℤ} {Y : Matrix K J ℤ}

open WilliamsSSE.Linear

theorem insert_pair (a : Frame A l q) (b : Frame D r q) (p : Pair A D l r q X Y k) :
    ∃ x y, Order.Cross (Filtered.time (block_time a b)) (Filtered.fst A D l r) (Filtered.snd A D l r) x y k ∧
    x.val=fromBlocks 0 X 0 0 ∧ y.val=fromBlocks 0 0 Y 0 := by
  let x : blocks A D l r := ⟨fromBlocks 0 X 0 0,member_iff.mpr
    ⟨by simp [diagPair,fromBlocks_multiply,p.lag.forward],
      allowed.mpr ⟨fun _ _ _ => rfl,p.along,fun _ _ _ => rfl,fun _ _ _ => rfl⟩⟩⟩
  let y : blocks A D l r := ⟨fromBlocks 0 0 Y 0,member_iff.mpr
    ⟨by simp [diagPair,fromBlocks_multiply,p.lag.reverse],
      allowed.mpr ⟨fun _ _ _ => rfl,fun _ _ _ => rfl,p.across,fun _ _ _ => rfl⟩⟩⟩
  refine ⟨x,y,⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩,rfl,rfl⟩ <;> apply Subtype.ext <;>
    simp [Filtered.fst,Filtered.snd,x,y,Filtered.time,diagPair,fromBlocks_multiply,fromBlocks_diagonal_pow,
      p.lag.first,p.lag.second,pow_mul]

end WilliamsSSE.Paper.StableOrder
end
