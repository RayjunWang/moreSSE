import Paper.XiCoordinates

/-! # Transport to an integral power basis -/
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

theorem lattice_clock (p : Basis ι K M) (a : 𝓞 K) (x : ι → 𝓞 K) :
    latticeMap p (clock ι a x)=(a:K) • latticeMap p x := by
  apply p.equivFun.injective
  rw [coordinates,map_smul,coordinates]
  funext i
  change algebraMap (𝓞 K) K (clock ι a x i) = (a:K) * (x i:K)
  rw [clock_apply,map_mul]

theorem lattice_operator (e : X.map (algebraMap (𝓞 K) K)=LinearMap.toMatrix p p u)
    (x : ι → 𝓞 K) : latticeMap p (operator X x)=u (latticeMap p x) := by
  apply p.equivFun.injective
  rw [coordinates,p.equivFun_apply,← LinearMap.toMatrix_mulVec_repr p,← p.equivFun_apply,
    coordinates,← e,operator_apply]
  exact funext fun j => RingHom.map_mulVec (algebraMap (𝓞 K) K) X x j

theorem Measured.coordinate [NumberField K] (hn : 0<N) (r : Measured s N v)
    (o : ∀ x, s.A x=(a:K) • x) (y : ∀ x, s.U x=u x)
    (h : Function.Injective s.U) (e : X.map (algebraMap (𝓞 K) K)=LinearMap.toMatrix p p u)
    (g : Reflects N a X) : v=xi N (a:K) (X.det:K) := by
  obtain ⟨⟨m,b,t⟩,w⟩ := g
  apply Eq.trans _ w
  apply r.reading (a:=integral_matrix t) hn (lattice_inj p) (lattice_full p) _ _ h
  · exact fun x => (lattice_clock p a x).trans (o _).symm
  exact fun x => (lattice_operator e x).trans (y _).symm

end WilliamsSSE.Paper.LatticeCharacter
end
