import Paper.TransportTarget

/-! # Identifying the diagonal Schur lift with the torus word in sorted order -/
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

theorem Quiet.ordinary (a : Quiet h P) (e : Fin n ↪ ℕ) (k : ℕ) (u : s.Nodup) :
    normal N k e s P=pivots N k e P s := by
  induction s with
  | nil => rfl
  | cons p s ih =>
    rw [List.nodup_cons] at u
    have w := mapped_not_mem e u.1
    have l (i : ℕ) (t : i ∈ s.map e) :
        SchurLift.left (readAt N e P) (e p) i=0 := by
      obtain ⟨i,b,rfl⟩ := List.mem_map.mp t
      have z : p ≠ i := fun y => u.1 (y ▸ b)
      rw [SchurLift.left,readAt_entry,(a.all p i z).2,zero_mul]
    have r (i : ℕ) (t : i ∈ s.map e) :
        SchurLift.right (readAt N e P) (e p) i=0 := by
      obtain ⟨i,b,rfl⟩ := List.mem_map.mp t
      have z : p ≠ i := fun y => u.1 (y ▸ b)
      rw [SchurLift.right,readAt_entry,(a.all p i z).1,zero_mul]
    have y : Agree (SchurLift.eliminate (readAt N e P) (e p)) (readAt N e P) (s.map e) := by
      intro i b j _
      rw [SchurLift.eliminate,l _ b,zero_mul,sub_zero]
    rw [normal,List.map_cons,SchurLift.lift,Roots.col_zero _ w l,one_mul,Roots.row,
      Roots.col_zero _ w r,inv_one,mul_one,congruent y,diagWord,readAt_entry]
    change normal N k e s P * pivot N k e P p=_
    rw [ih u.2,pivots,pivots,List.reverse_cons,List.map_append,List.map_singleton,
      List.prod_append,List.prod_singleton]

theorem Quiet.chart (a : Quiet h P) (e : Fin n ↪ ℕ) (k : ℕ) :
    SchurLift.chart N k e P=pivots N k e P (List.finRange n) := by
  rw [← a.ordinary e k (List.nodup_finRange n),normal,← List.ofFn_eq_map]
  rfl

theorem Output.only (z : Output h P xs) (w : spare k e)
    (u : ∀ i ∈ s, i ∉ xs.map Prod.fst) :
    (s.map (pivot N k e P)).prod=1 := by
  induction s with
  | nil => rfl
  | cons i s ih =>
    have a : reduce N (P i i)=↑(1:(RingAt N)ˣ) := z.unused i (u _ (by simp))
    rw [List.map_cons,List.prod_cons,pivot_as h z.valid a,tor_one (w i),one_mul]
    exact ih (fun j b => u j (by simp [b]))

theorem Output.terms (z : Output h P xs) (e : Fin n ↪ ℕ) (k : ℕ) :
    ((xs.map Prod.fst).map (pivot N k e P)).prod=Transport.terms h e k xs := by
  rw [Transport.terms,Reading.word,slots,List.map_map,List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro r t
  exact pivot_as h z.valid (z.known _ t)

theorem Output.chart (a : g.length ≤ n) (z : Output h P (target n g)) (w : spare k e) :
    SchurLift.chart N k e P=Transport.terms h e k (target n g) := by
  rw [z.toQuiet.chart,pivots,← z.terms,target_fst a,front]
  have d := (List.nodup_append'.mp
    (show (((List.finRange n).take g.length)++(List.finRange n).drop g.length).Nodup from
      by rw [List.take_append_drop];exact List.nodup_finRange _)).2.2
  have b (i : Fin n) (x : i ∈ ((List.finRange n).drop g.length).reverse) :
      i ∉ (target n g).map Prod.fst := by
    rw [target_fst a,front,List.mem_reverse]
    exact fun j => d j (List.mem_reverse.mp x)
  conv_lhs => rw [← List.take_append_drop g.length (List.finRange n)]
  rw [List.reverse_append,List.map_append,List.prod_append,z.only w b,one_mul]

end WilliamsSSE.Paper.Transport
end
