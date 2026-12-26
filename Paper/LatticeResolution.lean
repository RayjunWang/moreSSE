import Paper.LatticePrime
import Paper.LatticeField

/-! # An equivariant presentation whose two free systems are identical -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module Matrix LinearMap
variable {M H T E : Type} [AddCommGroup M] [AddCommGroup H] [AddCommGroup T] [AddCommGroup E]
  {n m k N l : ℕ}
variable {a : System M k} {b : System H k} {c : System T k}
  {f : M →ₗ[ℤ] H} {g : H →ₗ[ℤ] T}

def System.ofPowers (W : End ℤ M) (i j l k : ℕ) (h : j+l=i*k) : System M k where
  A := W^i
  U := W^j
  V := W^l
  comm := by rw [← pow_add,← pow_add,add_comm]
  rev := by rw [← pow_add,← pow_add,add_comm]
  left := by rw [← pow_add,← pow_mul,add_comm,h]
  right := by rw [← pow_add,← pow_mul,h]

theorem times_carries (a : System M k) (p : ℕ) : Carries a a (times p M) := by
  constructor <;> intro x <;> simp [times]

theorem Simple.resolution [Finite M] [Nontrivial M] (h : Simple a) (hk : 0 < k) (u : a.A≠0) :
    ∃ (n p : ℕ) (f : (Fin n → ℤ) →ₗ[ℤ] M) (s : System (Fin n → ℤ) k),
      Sequence (times p (Fin n → ℤ)) f ∧ Carries s s (times p (Fin n → ℤ)) ∧ Carries s a f := by
  obtain ⟨⟨p,hp,q⟩,C,i,j,l,w,b,d,e⟩ := h.powers hk u
  obtain ⟨n,f,t⟩ := presentation hp q
  obtain ⟨W,hW⟩ := Module.projective_lifting_property f (C.comp f) t.onto
  have r (v : Fin n → ℤ) : f (W v)=C (f v) := DFunLike.congr_fun hW v
  let s := System.ofPowers W i j l k w
  refine ⟨n,p,f,s,t,times_carries _ _,?_⟩
  constructor
  · intro x
    rw [← b]
    exact power_along r _ _
  · intro x
    rw [← d]
    exact power_along r _ _
  intro x
  rw [← e]
  exact power_along r _ _

end WilliamsSSE.Paper.LatticeCharacter
end
