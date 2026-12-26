import Paper.LocalityExtra

/-! # Exact invariance under the choice of a common complement -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Locality
open Williams Williams.StationaryTriangles WilliamsSSE.Calm WilliamsSSE.Bridge
open Matrix Polynomial WilliamsSSE.Delay WilliamsSSE.Elementary Filter
variable {I : Type} [Fintype I] [DecidableEq I] {M : Type} [AddCommGroup M] [Module Z M]
  {N m k d w H : ℕ} {A B D C E T : Block I} {a b : I → M}
  {s : I → ℤ} {P Q : Matrix I I Z}
open Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Williams.Congruence Williams.Congruence.Slots
variable {e : I ↪ ℕ} {U V W : Matrix I I Z}
variable {R S : Type} [CommRing R] [CommRing S] {T₁ T₂ : St S}
  {J : Matrix I I S} {Y : Matrix I I R} {y : St R}

theorem common (φ : R →+* S) (onto : Function.Surjective φ)
    (p : Preserves e T₁ J) (q : Preserves e T₂ J)
    (det : Y.det=1) (a : Displays e y Y) (v : St R) :
    Character.comparison φ T₁ T₁ y v = Character.comparison φ T₂ T₂ y v := by
  have c := spare_commutes φ onto (exterior p q) det a
  have t := Character.left_extra (Z₀:=T₂) (Z₁:=T₂) (w:=v) φ _ c
  rwa [inv_mul_cancel_right] at t

theorem push_down (h : N ≤ k) (z : St Z) :
    push (downgrade h) (push (Truncation.reduce k) z) = push (Truncation.reduce N) z := by
  rw [← MonoidHom.comp_apply,push_comp]
  have g : (downgrade h).comp (Truncation.reduce k) = Truncation.reduce N :=
    RingHom.ext (downgrade_reduce h)
  rw [g]

theorem reduced (h : N ≤ k) (t : Lifts e N P Q a b)
    {W : St (RingAt k)} (p : Preserves e W ((Truncation.reduce k).mapMatrix P))
    {z : St Z} (q : push (Truncation.reduce N) z = 1) :
    push (downgrade h) (Character.comparison (Truncation.reduce k) W W (z*t.u) t.v)
      = t.raw := by
  have f := Detection.shallow p h (P:=P) rfl
  refine Eq.trans ?_ (common _ (PolynomialCase.onto _) f t.src t.det t.left_lift t.v)
  unfold Character.comparison
  rw [map_mul,map_mul,map_mul,map_inv,map_inv,push_down,push_down,map_mul,q,one_mul]

end WilliamsSSE.Paper.Locality
end
