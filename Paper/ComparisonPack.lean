import Paper.ComparisonRange
import Paper.CornerContinue

/-! # Short products preserving the existence of a positive factorization -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Comparison
open Matrix Williams Williams.PositiveDelay WilliamsSSE.Linear
open Williams.Components hiding Allowed Recurrent Phases
open WilliamsSSE.Signed (Chain)
open Prescription (Admissible)
open WilliamsSSE.Paper.Corner WilliamsSSE.Filtered Module
variable {E : Type} [Ring E] [Algebra ℚ E] {Λ : Subring E} {e f z : E}
  {O : Object Λ z e} {s : ℕ} {o : Basis (Fin s) ℚ E}
variable {J K P : Type} [Fintype J] [LinearOrder J] [Fintype K] [DecidableEq K]
  [PartialOrder P] [DecidableEq P] [Fintype P]
  {A : Matrix J J ℕ} {D : Matrix K K ℕ} {l : J → P} {r : K → P}
  {ψ : E →ₗ[ℚ] Matrix (J ⊕ K) (J ⊕ K) ℚ} {η θ q c : ℕ}
  {a : Linear.Frame A l q} {b : Linear.Frame D r q}

theorem compress (ra : Components.Recurrent A) (d : 0<q)
    (obs : Observation Λ o (combined A D) ψ η θ)
    (w : Clock Λ z (combined A D) ψ (port a b) q c)
    (u : Mark ψ (port a b) c e (Filtered.fst A D l r)) (t : z ∈ Λ)
    (T : Set (Loop O)) (h : All T) (seed x : Corner.Pair Λ z e f)
    (good : WordLift a b ψ x.forward) :
    let k := Comparisons.stateBits (Fintype.card J)
    ∃ v : List (Loop O × ℕ), v.length ≤ k ∧ (∀ a ∈ v, a.1 ∈ T ∧ a.2<2^k) ∧
      WordLift a b ψ (seed.adjust (evaluate v)).forward := by
  choose n j using fun v : Loop O => acts_loop obs w u t v
  let m (v : Loop O) := functionAt D (n v)
  have mul (v w' : Loop O) : m (v*w')=m v*m w' := by
    have p := (j w').product obs w (j v)
    have g := (j (v*w')).same p
    rw [map_mul,MulOpposite.unop_mul] at g
    exact g
  let φ := MonoidHom.mk' m mul
  obtain ⟨u₀,rfl⟩ := seed.exists_adjustment O x
  obtain ⟨f₀,y,r₀⟩ := range_size ra d a φ (fun x => ⟨n x,rfl⟩)
  let _ := f₀
  obtain ⟨v,g,z₀,v₀⟩ := thin r₀ y (h φ.rangeRestrict u₀)
  have e : φ (evaluate v)=φ u₀ := congrArg Subtype.val v₀
  refine ⟨v,g,z₀,?_⟩
  obtain ⟨i,l₀,p⟩ := same_at (σ:=φ) (a:=state D 1) seed (DFunLike.congr_fun e _)
  rw [← p]
  exact (j i).keeps obs w l₀ good

end WilliamsSSE.Paper.Comparison
end
