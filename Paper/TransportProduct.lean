import Paper.TransportFinish

/-! # Recovering the complete list of short loops from the determinant -/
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

theorem Quiet.matrix (z : Quiet h P) :
    (reduce N).mapMatrix P=Matrix.diagonal (fun i => reduce N (P i i)) := by
  ext i j
  change reduce N (P i j)=_
  rw [Matrix.diagonal_apply]
  split
  · subst j;rfl
  exact (z.all _ _ (by assumption)).1

theorem Output.remaining (z : Output h P xs) (u : ∀ i ∈ s, i ∉ xs.map Prod.fst) :
    (s.map fun i => reduce N (P i i)).prod=1 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    rw [List.map_cons,List.prod_cons,z.unused i (u _ (by simp)),one_mul]
    exact ih (fun j b => u j (by simp [b]))

theorem Output.determinant (a : g.length ≤ n) (z : Output h P (target n g)) :
    reduce N P.det=↑(g.map (zeta h)).prod := by
  let f := fun i => reduce N (P i i)
  have d := (List.nodup_append'.mp
    (show (((List.finRange n).take g.length)++(List.finRange n).drop g.length).Nodup from
      by rw [List.take_append_drop];exact List.nodup_finRange _)).2.2
  have b (i : Fin n) (x : i ∈ (List.finRange n).drop g.length) :
      i ∉ (target n g).map Prod.fst := by
    rw [target_fst a,front,List.mem_reverse]
    exact fun j => d j x
  have t := z.remaining b
  have j : ((target n g).map Prod.fst).map f =
      ((target n g).map Prod.snd).map (fun d => (zeta h d:RingAt N)) := by
    rw [List.map_map,List.map_map];exact List.map_congr_left z.known
  have y : (target n g).map Prod.snd=g := List.map_snd_zip (total_front a).ge
  rw [target_fst a,front,List.map_reverse,y] at j
  have v := congrArg List.prod j
  rw [List.prod_reverse] at v
  rw [RingHom.map_det,z.toQuiet.matrix,Matrix.det_diagonal,← List.prod_ofFn,List.ofFn_eq_map]
  change ((List.finRange n).map f).prod=_
  conv_lhs => rw [← List.take_append_drop g.length (List.finRange n)]
  rw [List.map_append,List.prod_append,v,show (((List.finRange n).drop g.length).map f).prod=1 from t,mul_one]
  have l := (map_list_prod (Units.coeHom (RingAt N)) (g.map (zeta h))).symm
  rw [List.map_map] at l
  exact l

end WilliamsSSE.Paper.Transport
end
