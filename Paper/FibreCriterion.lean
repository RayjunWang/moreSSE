import Paper.FibreWords

/-! # Equality modulo the image of the full stable K₂ of the source -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fibre
open Williams Williams.Restriction Williams.Restriction.Stable Matrix
open Williams.Congruence (Displays extend)
open Williams.Stability (pad)
open Williams.Depth (Word)
universe u
variable {R S : Type*} [CommRing R] [CommRing S]
  {n : Type u} [Fintype n] [DecidableEq n] {l : n ↪ ℕ}
  {z w : St R} {A B : Matrix n n R}
variable (φ : R →+* S)

open Williams.Congruence.Character Williams.Congruence.Reduced

/-- Lemma 3.4 with an arbitrary surjective ring map and fixed lifts. -/
theorem criterion [IsNoetherianRing R] (hd : ringKrullDim R ≤ 2)
    (sz : 4 ≤ Fintype.card n) (onto : Function.Surjective φ)
    (ha : Displays l z A) (hb : Displays l w B) :
    Parallel φ A B ↔ out φ (push φ z) = out φ (push φ w) := by
  constructor
  · intro h
    obtain ⟨a,b,u,v,e⟩ := lifts φ l h
    rw [same φ ha u,same φ hb v,e]
  intro h
  have g : out φ (comparison φ 1 1 z w) = 1 := by
    unfold comparison
    rw [inv_one,one_mul,mul_one,map_mul,map_inv,h,mul_inv_cancel]
  obtain ⟨v,hv,e⟩ := (exact_zero φ).mp g
  unfold comparison at e
  rw [inv_one,one_mul,mul_one] at e
  obtain ⟨X,p,left,right⟩ := descend φ hd sz onto ha (hb.of_project hv) (mul_inv_eq_one.mp e)
  rw [← left,← right]
  exact letters φ p

end WilliamsSSE.Paper.Fibre
end
