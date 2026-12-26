import Paper.ImageEnd

/-! # A signed lag of positive length gives a short signed word with literal forward product -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}
variable {F : Z m m} {G : Z n n} {X : Z m n} {i j : ℕ}

def imageBits (m a t l : ℕ) := coordBits m (frameBits m a t l) t
def wordBits (m n a b t l : ℕ) :=
  ladderBits m a t l + ladderBits n b (imageBits m a t l) l

theorem literal {V : Z n m} (u : Small a F) (v : Small b G) (x : Small t X)
    (e : F*X=X*G) (f : X*V=F^l) (g : V*X=G^l) (p : 0 < l) :
    Path (max m n) (wordBits m n a b t l) F G X (l+l) := by
  obtain ⟨k,hk,C,h,c⟩ := choose_layer u x (show l ≤ l from le_rfl)
  obtain ⟨T,w,y⟩ := ladder u x e p le_rfl hk h c
  obtain ⟨E,r⟩ := h.factor
  have z : Small (imageBits m a t l) E := coordinate h.independent c x r
  obtain ⟨S,s⟩ := quotient h f r
  have y' := dual_time h y e r
  have u' := dual_layer s (show V*C*E=G^l by rw [Matrix.mul_assoc,r,g])
  have v' : Small b Gᵀ := fun i j => v j i
  have z' : Small (imageBits m a t l) Eᵀ := fun i j => z j i
  obtain ⟨T',w',y''⟩ := ladder v' z' y' p le_rfl (dual_dimension s) u'
    (z'.weaken (by unfold frameBits;omega))
  have et : T' = Tᵀ := cancel u'.independent (y''.trans y')
  rw [et] at w'
  have q := w'.dual
  rw [transpose_transpose,transpose_transpose,transpose_transpose] at q
  have e₁ := w.weaken (le_max_left m n)
    (show ladderBits m a t l ≤ wordBits m n a b t l from Nat.le_add_right ..)
  have e₂ := q.weaken (le_max_right m n) (t:=wordBits m n a b t l) (Nat.le_add_left ..)
  rw [← r]
  exact e₁.join e₂

theorem signed {V : Z n m} (u : Small a F) (v : Small b G) (x : Small t X)
    (h : Williams.PositiveDelay.Signed F G X V l) (p : 0 < l) :
    Path (max m n) (wordBits m n a b t l) F G X (l+l) :=
  literal u v x h.forward h.first h.second p

end WilliamsSSE.Paper.ImageBasis
end
