import Paper.TapeDevice

/-! # Deterministic tracks and remaining distances -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {Q : Type} {k m i j x y l d : ℕ}
variable {M : Device Q k} {a b c : Point Q k}

theorem Track.left (h : Track M m d a b) : Within m a := by
  cases h with
  | nil p | cons p => exact p

theorem Track.right (h : Track M m d a b) : Within m b := by
  induction h with
  | nil p => exact p
  | cons _ _ _ ih => exact ih

theorem Track.join (h : Track M m i a b) (w : Track M m j b c) :
    Track M m (j+i) a c := by
  induction h with
  | nil => exact w
  | cons x e _ ih => exact .cons x e (ih w)

theorem Reaches.one (w : Within m a) (e : M.step a=some b) (v : Within m b) :
    Reaches M m a b := ⟨1,.cons w e (.nil v)⟩

theorem Reaches.join (h : Reaches M m a b) (w : Reaches M m b c) :
    Reaches M m a c := by
  obtain ⟨_,r⟩ := h
  obtain ⟨_,s⟩ := w
  exact ⟨_,r.join s⟩

theorem Reaches.right (h : Reaches M m a b) : Within m b := h.choose_spec.right

theorem Track.suffix (h : Track M m d a b) (v : i≤d) :
    ∃ c, Track M m i c b := by
  induction h with
  | nil p =>
    rw [Nat.eq_zero_of_le_zero v]
    exact ⟨_,.nil p⟩
  | @cons a b c d p e r ih =>
    by_cases u : i=d+1
    · subst i
      exact ⟨_,.cons p e r⟩
    exact ih (by omega)

theorem Track.unique (h : Track M m i a b) (v : Track M m j a c)
    (u : M.step b=none) (w : M.step c=none) : i=j ∧ b=c := by
  induction h generalizing j c with
  | nil =>
    cases v with
    | nil => exact ⟨rfl,rfl⟩
    | cons _ e => rw [u] at e; contradiction
  | cons _ e _ ih =>
    cases v with
    | nil => rw [w] at e;contradiction
    | cons _ f q =>
      cases Option.some.inj (e.symm.trans f)
      obtain ⟨r,z⟩ := ih q u w
      exact ⟨congrArg Nat.succ r,z⟩

end Bit

end WilliamsSSE.Paper.Machine
end
