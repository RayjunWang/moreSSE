import Paper.BlockIncidence

/-!
# The middle vertex names each old edge exactly once
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.HigherBlock
open WilliamsSSE.Periods Decoration
open WilliamsSSE.Signed (Mat)
open scoped Classical Fin.CommRing Fin.NatCast
variable {m n k l N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat k k}

variable {e : Fin n ≃ Arcs A} (p : Packing A (source e) (target e))

def middleIndex (x : Arcs A) : Fin n := (p x.1 x.2.1 x.2.2).1

theorem source_mid (x : Arcs A) : (e (middleIndex p x)).1 = x.1 :=
  (mark_pos (Nat.zero_lt_of_lt (p x.1 x.2.1 x.2.2).2.1.isLt)).symm

theorem target_mid (x : Arcs A) : (e (middleIndex p x)).2.1 = x.2.1 :=
  mark_pos (Nat.zero_lt_of_lt (p x.1 x.2.1 x.2.2).2.2.isLt)

theorem parts_eq {i j : Fin m} (u v : Parts (source e) (target e) i j)
    (h : u.1 = v.1) : u = v := by
  obtain ⟨a,s,t⟩ := u
  obtain ⟨b,s',t'⟩ := v
  change a = b at h
  subst b
  obtain rfl : s = s' := mark_thin _ _ _
  obtain rfl : t = t' := mark_thin _ _ _
  rfl

theorem middle_injective : Function.Injective (middleIndex p) := by
  intro x y h
  have a := (source_mid p x).symm.trans ((congrArg (fun j => (e j).1) h).trans (source_mid p y))
  have b := (target_mid p x).symm.trans ((congrArg (fun j => (e j).2.1) h).trans (target_mid p y))
  obtain ⟨i,j,u⟩ := x
  obtain ⟨i',j',v⟩ := y
  change i = i' at a
  change j = j' at b
  subst i' j'
  have t := (p i j).injective (parts_eq (p i j u) (p i j v) h)
  rw [t]

def numbering : Fin n ≃ Arcs A :=
  (Equiv.ofBijective (middleIndex p)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨middle_injective p,Fintype.card_congr e.symm⟩)).symm

theorem numbered (x : Arcs A) : numbering p (middleIndex p x) = x :=
  (numbering p).apply_symm_apply x

end WilliamsSSE.Paper.Conjugacy.HigherBlock
end
