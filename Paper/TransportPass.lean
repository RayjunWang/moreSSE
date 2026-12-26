import Paper.TransportSupport

/-! # Transporting a given word by positive movements at zero relative cost -/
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
variable {i j p q : Fin n} {L : Matrix (Fin n) (Fin n) Z} {x y : Z}
open Scan
variable {s t : List (Fin n)} {f : Vec (RingAt N)}
  {Y₁ Y₂ : Table (RingAt N)}
open TriangleSymbol
variable {l₁ l₂ r₁ r₂ : St (RingAt N)} {α β γ : ℕ}

def Pass (e : Fin n ↪ ℕ) (s : List (Fin n)) (P Q : Matrix (Fin n) (Fin n) Z)
    (U V : St (RingAt N)) :=
  ∃ l r, Motion e P Q l r ∧ Inside e s l ∧ Inside e s r ∧ l*U=V*r

namespace Pass

theorem refl (e : Fin n ↪ ℕ) (s : List (Fin n)) (P : Matrix (Fin n) (Fin n) Z)
    (U : St (RingAt N)) : Pass e s P P U U :=
  ⟨1,1,Motion.refl _ _ _,Inside.one _ _,Inside.one _ _,by simp⟩

theorem join (a : Pass e s P Q U V) (b : Pass e s Q D V W) : Pass e s P D U W := by
  obtain ⟨l,r,f,x,y,z⟩ := a
  obtain ⟨l',r',g,x',y',z'⟩ := b
  exact ⟨_,_,f.join g,x'.mul x,y'.mul y,by rw [mul_assoc,z,← mul_assoc,z',mul_assoc]⟩

theorem mono (a : Pass e s P Q U V) (b : s ⊆ t) : Pass e t P Q U V := by
  obtain ⟨l,r,f,x,y,z⟩ := a
  exact ⟨_,_,f,x.mono b,y.mono b,z⟩

theorem append (a : Pass e s P Q U V) (w : ∀ r, Inside e s r → Commute W r) :
    Pass e s P Q (U*W) (V*W) := by
  obtain ⟨l,r,f,x,y,z⟩ := a
  exact ⟨_,_,f,x,y,by rw [← mul_assoc,z,mul_assoc,(w _ y).symm.eq,mul_assoc]⟩

theorem prepend (a : Pass e s P Q U V) (w : ∀ l, Inside e s l → Commute W l) :
    Pass e s P Q (W*U) (W*V) := by
  obtain ⟨l,r,f,x,y,z⟩ := a
  exact ⟨_,_,f,x,y,by rw [← mul_assoc,(w _ x).symm.eq,mul_assoc,z,mul_assoc]⟩

theorem apply (a : Pass e s P Q U V) (h : 0 < N) {g : Fin n → M}
    (p : Access E a₀ P g) : ∃ b, Access E a₀ Q b ∧ Nonempty (Arrow h e P Q g b U V 0) := by
  obtain ⟨l,r,f,_,_,z⟩ := a
  obtain ⟨b,t,⟨d⟩⟩ := f.run p
  exact ⟨b,t,⟨d.step (by rw [z,mul_inv_cancel_right]) h⟩⟩
end Pass

end WilliamsSSE.Paper.Transport
end
