import Paper.TransportAccess

/-! # The two endpoint changes disappear in the sign-gyration quotient -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Transport
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Williams.Congruence Williams.Congruence.Slots WilliamsSSE.Bridge
open Williams.StationaryTriangles Layers SchurLift
variable {n N k K : ℕ} {e : Fin n ↪ ℕ} {h : 0 < N}
  {M : Type} [AddCommGroup M] [Module Z M]
  {P Q D : Matrix (Fin n) (Fin n) Z} {a b c : Fin n → M}
  {U V W : St (RingAt N)} {v w : SG.Vector N}
open Matrix Finset
variable {m d l : ℕ} {X : Fin m ↪ Fin n} {Y : Fin d ↪ Fin n}
  {T : Fin l ↪ Fin n} {R : Type} [CommRing R]
variable {A : Matrix (Fin m) (Fin d) ℤ} {C : Matrix (Fin d) (Fin m) ℤ}
  {a₀ : Fin m → M} {b₀ : Fin d → M}
variable {B : Matrix (Fin m) (Fin m) ℤ} {F : Matrix (Fin d) (Fin d) ℤ}
  {G : Matrix (Fin l) (Fin l) ℤ} {c₀ : Fin l → M} {z z' : SG.Vector N}

open Signed Williams.Components Williams.PositiveDelay Williams.Rounding Williams.Crossing
open Williams.Subdivision Williams.Action Williams.Rounding.Hub
open Filter WilliamsSSE.Delay
variable {E : Mat m m} {J : Mat d d}

theorem Access.difference (p : Access E a₀ P a) (q : Access J b₀ Q b)
    (eq : SG.group E N = SG.group J N)
    (x : ∀ᶠ H : ℕ in atTop, ∀ {l : ℕ} (o : Fin l ≃ Site H (Fin n)),
      Stack.toll N o P Q a b=v) :
    v - Bridge.price (SG.rule N) (ints E) (ints J) a₀ b₀ ∈ SG.group E N := by
  obtain ⟨t,c⟩ := fits p.aug
  obtain ⟨u,g⟩ := fits q.aug
  obtain ⟨H,z,s,r⟩ := (x.and ((eventually_ge_atTop t).and (eventually_ge_atTop u))).exists
  let o := (Fintype.equivFin (Site H (Fin n))).symm
  obtain ⟨C,i,f⟩ := p.companion (c.mono s) o
  obtain ⟨D,j,l⟩ := q.companion (g.mono r) o
  rw [← z o,Stack.toll,← i,← j,price_add _ (f.model p.start) p.start (l.model q.start),
    price_neg _ p.start (f.model p.start),price_add _ p.start q.start (l.model q.start),
    ← add_assoc,add_right_comm,add_sub_cancel_right]
  refine (SG.group E N).add_mem ((SG.group E N).neg_mem (Phase.price_route p.start f N)) ?_
  rw [eq]
  exact Phase.price_route q.start l N

end WilliamsSSE.Paper.Transport
end
