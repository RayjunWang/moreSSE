import Paper.ImageCoordinates
import Paper.Minors

/-! # The increasing time power and the fixed column image -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}
variable {F : Z m m} {G : Z n n} {X : Z m n} {i j : ℕ}

def mix (F : Z m m) (X : Z m n) (i : ℕ) : Matrix (Fin m) (Fin n ⊕ Fin m) ℤ :=
  Matrix.of fun u => Sum.elim (X u) ((F^i) u)

theorem mix_eval (F : Z m m) (X : Z m n) (i : ℕ) (v : Fin n ⊕ Fin m → ℤ) :
    mix F X i *ᵥ v = X *ᵥ (v ∘ Sum.inl) + F^i *ᵥ (v ∘ Sum.inr) := by
  ext u
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,mix,of_apply,Sum.elim_inl,Sum.elim_inr,
    Pi.add_apply,Function.comp_apply]

structure Layer (F : Z m m) (X : Z m n) (i : ℕ) (C : Z m k) : Prop where
  independent : Function.Injective C.mulVec
  image : ∀ y, Minors.generated C y ↔ ∃ x z, X *ᵥ x + F^i *ᵥ z = y

theorem layer (v : Base (mix F X i) C) : Layer F X i C := by
  refine ⟨v.independent,fun y => ?_⟩
  unfold Minors.generated
  rw [← v.covers]
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨_,_,(mix_eval F X i x).symm⟩
  rintro ⟨x,z,rfl⟩
  exact ⟨Sum.elim x z,mix_eval F X i _⟩

def frameBits (m a t l : ℕ) := m+(t+(m+a)*l)

theorem choose_layer (u : Small a F) (v : Small t X) (h : i ≤ l) :
    ∃ k ≤ m, ∃ C : Z m k, Layer F X i C ∧ Small (frameBits m a t l) C := by
  have e : Width (mix F X i) (t+(m+a)*l) := by
    have s : (m+a)*i ≤ (m+a)*l := Nat.mul_le_mul_left _ h
    intro j z
    cases z with
    | inl x => exact v.weaken (show t ≤ t+(m+a)*l by omega) j x
    | inr y => exact (u.pow i).weaken (show (m+a)*i ≤ t+(m+a)*l by omega) j y
  obtain ⟨k,w,C,p,q⟩ := basis e
  exact ⟨k,w,C,layer p,q⟩

theorem start (F : Z m m) (X : Z m n) : Layer F X 0 (1 : Z m m) := by
  refine ⟨fun _ _ p => by simpa using p,fun y => ⟨fun _ => ⟨0,y,by simp⟩,fun _ => ⟨y,by simp⟩⟩⟩

end WilliamsSSE.Paper.ImageBasis
end
