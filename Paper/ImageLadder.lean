import Paper.ImagePath

/-! # A chain to any specified basis at a positive level -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}
variable {F : Z m m} {G : Z n n} {X : Z m n} {i j : ℕ}

def stepBits (m a b : ℕ) := coordBits m b (m+(a+b))

theorem append {D : Z m r} {T : Z k k} (u : Small a F) (e : F*X=X*G)
    (p : k ≤ m) (q : r ≤ m) (v : Layer F X i C) (w : Layer F X (i+1) D)
    (c : Small b C) (d : Small b D) (y : C*T=F*C)
    (h : Path m (stepBits m a b) F T C i) :
    ∃ H, Path m (stepBits m a b) F H D (i+1) ∧ D*H=F*D := by
  obtain ⟨R,hr⟩ := v.inclusion w
  obtain ⟨S,hs⟩ := v.move w e
  have f : T = R*S := cancel v.independent (by rw [y,← Matrix.mul_assoc,hr,hs])
  have g := coordinate v.independent c (d.weaken (show b ≤ m+(a+b) by omega)) hr
  have l := coordinate w.independent d (u.mul c) hs
  have a₀ := h.join (Path.step f rfl p q g l)
  rw [hr] at a₀
  exact ⟨_,a₀,by rw [← Matrix.mul_assoc,hs,Matrix.mul_assoc,hr]⟩

def ladderBits (m a t l : ℕ) := stepBits m a (frameBits m a t l)

theorem ladder (u : Small a F) (v : Small t X) (e : F*X=X*G)
    (p : 0 < i) (q : i ≤ l) (c : k ≤ m) (b : Layer F X i C)
    (s : Small (frameBits m a t l) C) :
    ∃ T, Path m (ladderBits m a t l) F T C i ∧ C*T=F*C := by
  induction i generalizing k with
  | zero => omega
  | succ i ih =>
    by_cases z : i = 0
    · subst i
      exact append u e le_rfl c (start F X) b ((Pivot.unit m).weaken (Nat.zero_le _))
        s (T:=F) (by simp) (.empty _ le_rfl)
    obtain ⟨k',hk,D,y,d⟩ := choose_layer u v (show i ≤ l by omega)
    obtain ⟨T,w,r⟩ := ih (by omega) (by omega) hk y d
    exact append u e hk c y b d s r w

end WilliamsSSE.Paper.ImageBasis
end
