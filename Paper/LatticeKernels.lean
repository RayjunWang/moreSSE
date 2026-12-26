import Paper.LatticeSquare

/-! # The two short exact sequences of the pullback -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}
variable {d : System E k} {w : E →ₗ[ℤ] E} {t : E →ₗ[ℤ] T}

def first (g : H →ₗ[ℤ] T) (t : E →ₗ[ℤ] T) : square g t →ₗ[ℤ] H :=
  (LinearMap.fst ℤ H E).comp (square g t).subtype

def second (g : H →ₗ[ℤ] T) (t : E →ₗ[ℤ] T) : square g t →ₗ[ℤ] E :=
  (LinearMap.snd ℤ H E).comp (square g t).subtype

def fstKernel (h : Sequence w t) (g : H →ₗ[ℤ] T) : E →ₗ[ℤ] square g t :=
  ((0 : E →ₗ[ℤ] H).prod w).codRestrict (square g t)
    (fun x => (map_zero g).trans (h.zero x).symm)

def sndKernel (h : Sequence f g) (t : E →ₗ[ℤ] T) : M →ₗ[ℤ] square g t :=
  (f.prod (0 : M →ₗ[ℤ] E)).codRestrict (square g t)
    (fun x => (h.zero x).trans (map_zero t).symm)

theorem fst_seq (h : Sequence w t) (g : H →ₗ[ℤ] T) :
    Sequence (fstKernel h g) (first g t) := by
  constructor
  · intro x y e
    exact h.inj (congrArg (second g t) e)
  · intro y
    obtain ⟨z,u⟩ := h.onto (g y)
    exact ⟨⟨(y,z),u.symm⟩,rfl⟩
  rintro ⟨⟨y,z⟩,e⟩
  change g y=t z at e
  constructor
  · intro r
    change y=0 at r
    subst y
    obtain ⟨x,q⟩ := (h.middle z).mp (e.symm.trans (map_zero g))
    exact ⟨x,Subtype.ext (Prod.ext rfl q)⟩
  rintro ⟨x,j⟩
  exact (congrArg (first g t) j).symm

theorem snd_seq (h : Sequence f g) (t : E →ₗ[ℤ] T) :
    Sequence (sndKernel h t) (second g t) := by
  constructor
  · intro x y e
    exact h.inj (congrArg (first g t) e)
  · intro z
    obtain ⟨y,u⟩ := h.onto (t z)
    exact ⟨⟨(y,z),u⟩,rfl⟩
  rintro ⟨⟨y,z⟩,e⟩
  change g y=t z at e
  constructor
  · intro r
    change z=0 at r
    subst z
    obtain ⟨x,q⟩ := (h.middle y).mp (e.trans (map_zero t))
    exact ⟨x,Subtype.ext (Prod.ext q rfl)⟩
  rintro ⟨x,j⟩
  exact (congrArg (second g t) j).symm

end WilliamsSSE.Paper.LatticeCharacter
end
