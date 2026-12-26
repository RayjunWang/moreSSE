import Paper.TransportStep

/-! # The exact pivot bill is the comparison at the two ordinary normalizers -/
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

theorem comparison (h : 0 < N) (w : Apart X Y) (kn : k ∉ List.ofFn e)
    (A : Matrix (Fin m) (Fin d) ℤ) (C : Matrix (Fin d) (Fin m) ℤ) :
    Character.comparison (reduce N) (norm N k e X (A*C)) (norm N k e Y (C*A))
      (lower e X Y C*upper e X Y A) (upper e X Y A*lower e X Y C) =
        (encode h (Scan.total h A C)).val := by
  have t : ∀ i, e i ≠ k := fun i z => kn (List.mem_ofFn.mpr ⟨i,z⟩)
  have z : k ∉ list e X ++ list e Y := by
    rw [List.mem_append,not_or]
    exact ⟨leave (fun i => t (X i)),leave (fun j => t (Y j))⟩
  have g := mixed_active N e w A C
  have p := g.xy_off (w.disjoint e)
  have u := SchurLift.relative h g (nodup e w) z
  have x := on_product (k:=k) (e:=e) (X:=X) (A*C) (g.productX (w.disjoint e))
  have y := on_product (k:=k) (e:=e) (X:=Y) (C*A) (g.productY (w.disjoint e))
  have a := reduce_upper (e:=e) (X:=X) (Y:=Y) A (fun i j => (p i j).1)
  have b := reduce_lower (e:=e) w C (fun j i => (p i j).2)
  change (family _).relative _ (list e X) (list e Y)
    (ordinary k (list e X) (jump _ (list e Y))) (ordinary k (list e Y) (jump _ (list e X))) = _ at u
  erw [x,y,Roots.relative,a,b,inv_inv] at u
  rw [Character.comparison,map_mul,map_mul,_root_.mul_inv_rev]
  exact u

def step (h : 0 < N) (w : Apart X Y) (kn : k ∉ List.ofFn e) (t : Tracks A C a₀ b₀) :
    Arrow h e (present X (A*C)) (present Y (C*A)) (names X a₀) (names Y b₀)
      (norm N k e X (A*C)) (norm N k e Y (C*A)) (Scan.total h A C) where
  toPair := letter w t
  lhs := lower e X Y C*upper e X Y A
  rhs := upper e X Y A*lower e X Y C
  left_lift := left_letter e w t
  right_lift := right_letter e w t
  comparison := comparison h w kn A C

end WilliamsSSE.Paper.Transport
end
