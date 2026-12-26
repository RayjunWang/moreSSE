import Paper.ResidueUpper

/-! # Looking only at the top coefficient of the requested truncation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Residues
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}

theorem drop (g : Permitted h x y) (hd : 0 < d) (l : d ≤ N) :
    SG.project l (digit h x y) = digit hd (downgrade l x) (downgrade l y) := by
  have u : Permitted hd (downgrade l x) (downgrade l y) := by
    rw [Permitted,← map_mul]
    change (aug hd).comp (downgrade l) (x*y)=0
    rw [aug_downgrade l hd h]
    exact g
  have v := congrArg (downgrade l) g.unit
  rw [map_mul,map_sub,map_one,map_mul] at v
  apply ext (h:=hd)
  rw [← map_neg,← truncate hd h l,read g g.unit,Factorial.mapped,read u v]

def slot (i : Fin N) := (⟨i.val,Nat.lt_succ_self _⟩ : Fin (i.val+1))

theorem at_slot (g : Permitted h x y) (i : Fin N) :
    digit h x y i = digit (Nat.succ_pos i.val) (downgrade i.isLt x)
      (downgrade i.isLt y) (slot i) := by
  rw [← drop g]
  rfl

theorem tau_good (h : 0 < N) (x : RingAt N) : Permitted h x (tau N) :=
  Permitted.either.mpr (Or.inr (aug_zero h))

theorem at_tau (h : 0 < N) (x : RingAt N) (i : Fin N) :
    digit h x (tau N) i =
      digit (Nat.succ_pos i.val) (downgrade i.isLt x) (tau (i.val+1)) (slot i) := by
  rw [at_slot (tau_good h x),downgrade_tau]

end WilliamsSSE.Paper.Residues
end
