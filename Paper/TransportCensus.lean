import Paper.TransportProduct

/-! # Euler uniqueness makes the final sorted list intrinsic -/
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

def Within (N : ℕ) (g : List ℕ) : Prop := ∀ i ∈ g, 0 < i ∧ i < N

def census (m : ℕ) (g : List ℕ) (i : Fin m) : ℤ := g.count (i.val+1)

theorem census_add (i : Fin m) (g : List ℕ) :
    census m ((i.val+1)::g)=Pi.single i 1 + census m g := by
  funext j
  rw [Pi.add_apply,Pi.single_apply,census,census,List.count_cons]
  by_cases w : j=i
  · subst j;simp [add_comm]
  have z : i.val ≠ j.val := fun u => w (Fin.ext u.symm)
  simp [w,z]

theorem census_representation (v : Within (m+1) g) :
    (g.map (zeta (Nat.succ_pos m))).prod=
      (Euler.units m (Euler.generate 1 (census m g))).toMul := by
  induction g with
  | nil =>
    have h : census m []=0 := by ext;simp [census]
    rw [h,map_zero,map_zero];rfl
  | cons d g ih =>
    obtain ⟨w,z⟩ := v d (by simp)
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero w.ne'
    let i : Fin m := ⟨d,Nat.lt_of_succ_lt_succ z⟩
    rw [List.map_cons,List.prod_cons,ih (fun k t => v k (by simp [t])),census_add i,
      map_add,Euler.single,one_smul,map_add,← Euler.units_basis i]
    rfl

theorem same_lengths (h : 0 < N) (a : Within N g) (b : Within N g')
    (w : (g.map (zeta h)).prod=(g'.map (zeta h)).prod) : g.Perm g' := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  rw [census_representation a,census_representation b] at w
  have t := (Euler.bijective (1:RingAt (m+1))).1
    (Euler.units_injective (Additive.toMul.injective w))
  apply List.perm_iff_count.mpr
  intro i
  by_cases e : 0 < i ∧ i < m+1
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero e.1.ne'
    have z := congrFun t ⟨i,Nat.lt_of_succ_lt_succ e.2⟩
    exact Nat.cast_injective (R:=ℤ) z
  rw [List.count_eq_zero_of_not_mem (fun z => e (a i z)),
    List.count_eq_zero_of_not_mem (fun z => e (b i z))]

theorem same_order (h : 0 < N) (a : Within N g) (b : Within N g')
    (w : (g.map (zeta h)).prod=(g'.map (zeta h)).prod)
    (c : g.Pairwise leLength) (d : g'.Pairwise leLength) : g=g' :=
  (same_lengths h a b w).eq_of_pairwise' c d

end WilliamsSSE.Paper.Transport
end
