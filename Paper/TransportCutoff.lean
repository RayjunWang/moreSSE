import Paper.TransportPrecision

/-! # Low part of the expansion of a scalar pivot -/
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
variable {a' b' : (RingAt N)ˣ} {u v' : RingAt N}
open Sorting
variable {d₀ b₁ : ℕ} {g g' : List ℕ}
variable {xs ys : List (Fin n × ℕ)} {b₀' : Fin n}
variable {r : Lane n} {rs rt : List (Lane n)}
variable {r₀ : List ℕ} {G₀ : List (List ℕ)}
variable {recipe : Fin m → List ℕ}
variable {other : Fin d → List ℕ} {uK : 0 < K}

def short (N : ℕ) (g : List ℕ) := g.filter fun t => decide (t < N)

theorem short_cons (N i : ℕ) (g : List ℕ) : short N (i::g) =
    if i < N then i::short N g else short N g := by
  simp [short,List.filter_cons]

theorem zeta_trivial (h : 0 < N) {a : ℕ} (v : N ≤ a) : zeta h a=1 := by
  apply Units.ext
  rw [zeta_val _ (h.trans_le v),pow_eq_zero_of_le v (tau_nil _),sub_zero,Units.val_one]

theorem high_pair (h : 0 < N) {a b : ℕ} (v : N ≤ a ∨ N ≤ b) :
    (torus h).pair a b=0 := by
  apply (encode_bijective h).1
  apply Subtype.ext
  rw [encode_zero]
  change (encode h (symbol h (zeta h a) (zeta h b))).val=1
  rw [encoded h _ _ (zeta_aug h b)]
  rcases v with v|v
  · rw [zeta_trivial h v,one_brace]
  rw [zeta_trivial h v,brace_one]

theorem short_product (h : 0 < N) (u : 0 < K) (t : N ≤ K) (g : List ℕ) :
    downgrade t (↑(g.map (zeta u)).prod : RingAt K) =
      ↑((short N g).map (zeta h)).prod := by
  induction g with
  | nil => simp [short]
  | cons a g ih =>
    have y : downgrade t (zeta u a:RingAt K)=(zeta h a:RingAt N) :=
      congrArg Units.val (zeta_drop h u t a)
    rw [List.map_cons,List.prod_cons,Units.val_mul,map_mul,ih,y,short_cons]
    split
    · rw [List.map_cons,List.prod_cons,Units.val_mul]
    next l => rw [zeta_trivial h (le_of_not_gt l),Units.val_one,one_mul]

theorem Lengths.within (b : Lengths h d₀ u g) : Within N g :=
  fun _ w => (b.bounds _ w).2

theorem Within.short (b : Within K g) (N : ℕ) : Within N (Transport.short N g) := by
  intro i w
  obtain ⟨m,d⟩ := List.mem_filter.mp w
  exact ⟨(b i m).1,of_decide_eq_true d⟩

theorem Blueprint.truncate (a : Blueprint uK E recipe) {f : Fin m → List ℕ}
    (b : Blueprint h E f) (t : N ≤ K) (i : Fin m) : short N (recipe i)=f i := by
  have z := congrArg (downgrade t) (a i).product
  rw [downgrade_reduce,resolved_precision h t,(b i).product,short_product h uK t] at z
  exact same_order h ((a i).within.short N) (b i).within (Units.ext z.symm)
    ((a i).sorted.filter _) (b i).sorted

end WilliamsSSE.Paper.Transport
end
