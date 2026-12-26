import Paper.XiTransport

/-! # The determinant formula for an integral one-column presentation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LatticeCharacter
open Module LinearMap NumberField
variable {K R ι : Type} [Field K] [CommRing R] [Fintype ι] [DecidableEq ι]
  {n m k N i j : ℕ} {a b c d : 𝓞 K}
open Matrix
variable {C D : Matrix ι ι R}
variable {M : Type} [AddCommGroup M] [Module K M]
  {u : End K M} {s : System M k} {v : SG.Vector N}
  {p : Basis ι K M} {X : Matrix ι ι (𝓞 K)}

theorem coe_det (e : X.map (algebraMap (𝓞 K) K)=LinearMap.toMatrix p p u) :
    (X.det:K)=LinearMap.det u := by
  rw [RingOfIntegers.coe_eq_algebraMap,RingHom.map_det]
  change (X.map (algebraMap (𝓞 K) K)).det=_
  rw [e,LinearMap.det_toMatrix]

def Based (u : End K M) :=
  ∃ (n : ℕ) (p : Basis (Fin n) K M) (X : Matrix (Fin n) (Fin n) (𝓞 K))
    (σ : Equiv.Perm (Fin n)) (x : Fin n),
    X.map (algebraMap (𝓞 K) K)=LinearMap.toMatrix p p u ∧ Almost X σ x

theorem Based.integral (p : Based u) : IsIntegral ℤ (LinearMap.det u) := by
  obtain ⟨n,q,Y,σ,x,e,_⟩ := p
  rw [← coe_det e]
  exact Y.det.2

theorem Measured.on_based [NumberField K] {α : K} (hn : 0<N)
    (r : Measured s N v) (z : α≠0) (g : IsIntegral ℤ α)
    (o : ∀ x, s.A x=α • x) (y : ∀ x, s.U x=u x)
    (h : Function.Injective s.U) (e : Based u)
    {β : K} (p : IsIntegral ℤ β) (t : LinearMap.det u*β=α^n) :
    Allowed α (LinearMap.det u) ∧ v=xi N α (LinearMap.det u) := by
  refine ⟨⟨n,integral_clears z t g e.integral p⟩,?_⟩
  obtain ⟨m,q,Y,σ,x,j,ac⟩ := e
  have l := coe_det j
  have f : Y.det * integer p = (integer g)^n := by
    apply RingOfIntegers.ext
    change algebraMap (𝓞 K) K _ = algebraMap (𝓞 K) K _
    rw [map_mul,map_pow]
    exact (congrArg (· * β) l).trans t
  rw [← l]
  exact r.coordinate hn (a:=integer g) o y h j (Reflects.almost hn z f ac)

end WilliamsSSE.Paper.LatticeCharacter
end
