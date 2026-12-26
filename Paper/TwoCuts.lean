import Paper.ProtectedSweep
import Paper.CutEdges

/-! # A common finite cut recording the switch of marked positions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Decoration
open Williams Williams.Rounding Williams.Crossing Matrix
open PowerSeries Rounding.Hub Phase Estimate Finset Filter
variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J] [Fintype J]
variable {p : Matching I J} {U V : Finset J}
  {k N : ℕ} {r R f : ℝ} {A B D H : Matrix I I S} {L : I → S}
  {d e : J → ℕ} {s : Estimate.Scale} {α β : I → ℤ} {x y : I → ℝ}
  {P Q T : I → S} {z w : S}

variable {C F : Matrix I I S}

def TwoCuts (N : ℕ) (p : Matching I J) (d e : J → ℕ)
    (U V : HubMatrix I) (A B : Matrix I I S) : Prop :=
  ∃ (W : HubMatrix I) (R T U' V' : Matrix I I S),
    SplitEdges N p d e W ∧ Colored N (hidden p) 1 U W R T ∧
    Colored N (hidden p.flip) 1 W V U' V' ∧ U'*R = A ∧ T*V' = B

omit [DecidableEq J] [Fintype J] in
theorem two_cuts (a : Valid (hub z D P Q)) (u : (1-z)*w = 1) (hr : 0 < r)
    (h : GuardPlain (hidden p) r 1 (schur w D P Q) (w • P) (w • Q) A B)
    (g : GuardPlain (hidden p.flip) r 1 (A*schur w D P Q*B)
      (A *ᵥ (w • P)) ((w • Q) ᵥ* B) C F)
    (b : Slow k P) (c : Slow k Q) (l : N < k)
    (t : ∀ j, N ≤ j → ∀ X Y, SplitEdges N p d e
      (sectionAt z j (A * schur w D P Q * B) X Y)) :
    ∃ D' T U, Passage k z w D P Q (C*A) (B*F) D' T U ∧
      TwoCuts N p d e (hub z D P Q) (hub z D' T U) (C*A) (B*F) := by
  rw [← hub_board u] at a
  obtain ⟨x,v⟩ := guarded_routes (N:=N) (by decide) hr h (board_data a)
  obtain ⟨y,w₁⟩ := guarded_routes (N:=N) (by decide) hr g x
  obtain ⟨n,hn,h₁,h₂⟩ := ((eventually_ge_atTop k).and (v.and w₁)).exists
  have l₀ : 0 < k := Nat.zero_lt_of_lt l
  have l₁ := Colored.high (o := hidden p) l
    (normalize k a (slow_scale b w) (slow_scale c w) n)
  have m := (l₁.lower (by decide : 0 < 1) l₀).skip h₁
  let T := chop n (C *ᵥ A *ᵥ (w • P))
  let V := chop n (((w • Q) ᵥ* B) ᵥ* F)
  let S₀ := C * (A * schur w D P Q * B) * F
  refine ⟨direct S₀ z T V,(1-z) • T,(1-z) • V,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,slow_scale (Slow.trim _ hn) _,slow_scale (Slow.trim _ hn) _⟩
    · rw [direct_eq,← hub_board u]
      exact m.goes.join h₂.goes
    · rw [direct_schur u]; simp only [S₀,Matrix.mul_assoc]
    · rw [restore u,← mulVec_mulVec]
      exact Same.from_cut y.entry _
    · rw [restore u,← vecMul_vecMul]
      exact Same.from_cut y.exit _
  · rw [direct_eq,← hub_board u]
    exact ⟨_,A,B,C,F,t n (l.le.trans hn) _ _,m,h₂,rfl,rfl⟩

end WilliamsSSE.Paper.Decoration
end
