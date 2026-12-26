import Paper.SaturationSmall
import Paper.PartnerCount
import Paper.Prescribed

/-! # Realizing every relative label by a primitive shift-equivalent partner -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Saturation
open Williams Williams.Components Williams.PositiveDelay Matrix
open Williams.Rounding Williams.Crossing Williams.Rounding.Hub WilliamsSSE.Bridge
open Signed (Mat)
variable {m n N k : ℕ} {A : Mat m m} {I : Type} [Fintype I] [DecidableEq I]
  {s : Estimate.Scale} {r R f : ℝ} {z : Z} {w : S} {L : I → Z}
  {M : Type} [AddCommGroup M] [Module Z M] {u : Fin m → M}

open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence
variable {e : I ↪ ℕ} {v y : St (RingAt k)} {P Q T D : Matrix I I Z}
  {a b : I → M}

theorem positive (ha : PrimitiveGraph A) (hf : Marker.Full A)
    (hn : 0 < N) (v : SG.Vector N) : Obtained A v := by
  let _ := ha.1
  have d := Bridge.canonical (turn (ints A))
  obtain ⟨I,t,c,s,r,R,f,k,z,w,L,o,hk,hc,h,H,nz⟩ := baseline hf d N
  obtain ⟨a,b,ha₀,g⟩ := budget o (hn.trans hk) H
  obtain ⟨δ,hδ,p⟩ := perturb (by omega) g ha₀ H.hr
  obtain ⟨i,e,P,y,hy,cost,q,l,init,m⟩ :=
    small hc H.hr h hδ hn (show N ≤ k+k by omega) (Layers.encode hn v).property
  obtain ⟨h₁,h₂⟩ := p _ init m
  have t := moved H o.ready.graph o.ready.live h₁ (fun i j => Bridge.polynomial (P i j))
  obtain ⟨_,⟨t⟩⟩ := cut_at i H.hr H.inv o.ready.enter o.ready.leave t h₂ (by positivity)
  exact t.achieves ha d o (nz i) hn hk hy cost q l

theorem realize (ha : PrimitiveGraph A) (hf : Marker.Full A) (N : ℕ) :
    Partners.Saturated A N := by
  intro v
  by_cases hn : 0 < N
  · exact positive ha hf hn v
  have q : N = 0 := by omega
  subst N
  refine ⟨_,A,Stationary.Rep.idRep _,ha,?_⟩
  obtain ⟨x,h⟩ := QuotientAddGroup.mk_surjective
    (Stationary.value 0 (Stationary.action (Stationary.Rep.idRep A)))
  exact h.symm.trans (congrArg QuotientAddGroup.mk (show x = v from funext fun j => Fin.elim0 j))

theorem saturated (ha : PrimitiveGraph A) (t : SG.Tail A N) :
    Partners.Saturated A N := realize ha (Decoration.ample_growth ha t) _

theorem index (ha : PrimitiveGraph A) (t : SG.Tail A N) :
    Nat.card (Partners.Fibre A) = (Partners.stabilizer A N).index :=
  Partners.index_given ha t (saturated ha t)

end WilliamsSSE.Paper.Saturation
end
