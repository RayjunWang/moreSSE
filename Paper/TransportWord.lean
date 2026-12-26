import Paper.TransportPath

/-! # A simultaneous polynomial realization of all the letters -/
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

open Filter

def Built (h : 0 < N) (B : Matrix (Fin m) (Fin m) ℤ)
    (F : Matrix (Fin d) (Fin d) ℤ) (a₀ : Fin m → M) (b₀ : Fin d → M) (v : SG.Vector N) :=
  ∀ᶠ n : ℕ in atTop, ∀ (e : Fin n ↪ ℕ) (k : ℕ), k ∉ List.ofFn e →
    ∀ (s : m ≤ n) (t : d ≤ n),
    Nonempty (Arrow h e (present (position s) B) (present (position t) F)
      (names (position s) a₀) (names (position t) b₀)
      (norm N k e (position s) B) (norm N k e (position t) F) v)

theorem Built.join (p : Built h B F a₀ b₀ v) (q : Built h F G b₀ c₀ w) :
    Built h B G a₀ c₀ (v+w) := by
  filter_upwards [p,q,eventually_ge_atTop d] with n x y u
  intro e k kn s t
  obtain ⟨i⟩ := x e k kn s u
  obtain ⟨j⟩ := y e k kn u t
  exact ⟨i.join j⟩

theorem Built.inv (p : Built h B F a₀ b₀ v) : Built h F B b₀ a₀ (-v) := by
  filter_upwards [p] with n x
  intro e k kn s t
  obtain ⟨i⟩ := x e k kn t s
  exact ⟨i.inv⟩

theorem Path.realizes (p : Path h M B F a₀ b₀ v w) :
    Built h B F a₀ b₀ v := by
  induction p with
  | refl u =>
    exact Eventually.of_forall (fun n e k _ s t => ⟨Arrow.refl _ _ _ _ _⟩)
  | @letter m d A C _ u =>
    filter_upwards [eventually_ge_atTop (m+d),eventually_ge_atTop (d+d)] with n a b
    intro e k kn s t
    exact basic h u s t a b kn
  | join _ _ x y => exact x.join y
  | inv _ x => exact x.inv

end WilliamsSSE.Paper.Transport
end
