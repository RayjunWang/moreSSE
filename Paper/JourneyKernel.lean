import Paper.JourneyRoute

/-! # Injectivity of the induced endomorphism on a stabilized image -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m n r k l b d i j : ℕ} {F G H : Board m}

theorem regular {T : Board r} {C S : Pivot.Z m r}
    (a : Function.Injective C.mulVec) (z : F^m*S=C) (e : C*T=F*C) : T.det ≠ 0 := by
  intro h
  obtain ⟨u,w,v⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  let W : Matrix (Fin r) Unit ℤ := Matrix.of fun i _ => u i
  have d : T*W=0 := Matrix.ext fun i _ => congrFun v i
  have g : F^(m+1)*(S*W)=0 := by
    rw [pow_succ',← Matrix.mul_assoc _ S,Matrix.mul_assoc F (F^m),z,← e,Matrix.mul_assoc,d,
      Matrix.mul_zero]
  have l (i : Fin m) : (F^m*(S*W)) i () = 0 := by
    refine tail_zero (C:=F) (Z:=S*W) (m:=m+1) i () ?_ m (Fintype.card_fin _).le
    intro t p
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le p
    rw [Nat.add_comm,pow_add,Matrix.mul_assoc,g,Matrix.mul_zero]
    rfl
  apply w
  apply a
  rw [mulVec_zero]
  funext i
  have y := l i
  rw [← Matrix.mul_assoc,z] at y
  exact y

open ImageBasis

theorem reaches_image {c : ℕ} (u : Pivot.Small c F) (t : 0<m) :
    ∃ r, ∃ _e : r ≤ m, ∃ T : Board r, T.det ≠ 0 ∧
      ∃ C : Pivot.Z m r, ImageBasis.Path m (ladderBits m c ((m+c)*m) m) F T C m := by
  obtain ⟨r,e,C,h,w⟩ := choose_layer u (u.pow m) (le_refl m)
  obtain ⟨T,z,a⟩ := ImageBasis.ladder u (u.pow m)
    (G:=F) (by rw [← pow_succ',← pow_succ]) t le_rfl e h w
  obtain ⟨S,k⟩ := h.last (V:=1) (Matrix.mul_one _)
  exact ⟨r,e,T,regular h.independent k a,C,z⟩

end Journey

end WilliamsSSE.Paper.Machine
end
