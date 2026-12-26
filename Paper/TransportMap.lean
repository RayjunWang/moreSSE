import Paper.TransportRect

/-! # Mapping a rectangle into truncated series -/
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

theorem map_rect {S : Type} [CommRing S] (φ : R →+* S) (A : Table R) (l t : List ℕ) :
    push φ ((family _).rect A l t)=(family _).rect (SchurLift.image φ A) l t := by
  induction t with
  | nil => rw [Roots.rect,Roots.rect,map_one]
  | cons p t ih =>
    rw [Roots.rect,Roots.rect,map_mul,ih,push_col _ _ (family _) (fun i j a => push_root _ i j a)]
    rfl

theorem rect_eq (B : Table R) (e : Fin n ↪ ℕ) (X : Fin m ↪ Fin n) (Y : Fin d ↪ Fin n)
    (A : Matrix (Fin m) (Fin d) R) (u : ∀ i j, B (e (X i)) (e (Y j))=A i j) :
    (family _).rect B (list e X) (list e Y)=shear e X Y A := by
  apply Roots.rect_congr
  intro i hi j hj
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hi
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hj
  exact (u i j).trans (entry e X Y A i j).symm

theorem map_shear {S : Type} [CommRing S] (φ : R →+* S) (A : Matrix (Fin m) (Fin d) R) :
    push φ (shear e X Y A)=shear e X Y (A.map φ) := by
  rw [shear,map_rect]
  apply rect_eq
  intro i j
  rw [SchurLift.image,entry]
  rfl

theorem spread_neg (A : Matrix (Fin m) (Fin d) R) :
    spread X Y (-A)= -spread X Y A := by
  rw [spread,spread,Matrix.mul_neg,Matrix.neg_mul]

theorem shear_sub (e : Fin n ↪ ℕ) (g : Apart X Y) (A : Matrix (Fin m) (Fin d) R) :
    Displays e (shear e X Y (-A)) (1-spread X Y A) := by
  rw [sub_eq_add_neg,← spread_neg]
  exact shear_display e g _

theorem stable_sub (g : Apart X Y) (A : Matrix (Fin m) (Fin d) R) :
    Elementary.StableWord (1-spread X Y A) := fun e => ⟨_,shear_sub e g A⟩

theorem negative (g : Apart X Y) (A : Matrix (Fin m) (Fin d) R) :
    shear e X Y (-A)=(shear e X Y A)⁻¹ := by
  have z := (family R).rect_neg (entries e X Y A) (g.disjoint e)
  rw [← rect_eq (-(entries e X Y A)) e X Y (-A) (fun i j => by simp [entry]),z]
  rfl

end WilliamsSSE.Paper.Transport
end
