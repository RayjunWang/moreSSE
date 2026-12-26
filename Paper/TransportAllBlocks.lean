import Paper.TransportExterior

/-! # Simultaneous loop extraction on every vertex -/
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

theorem extract_all (v : Quiet h P) (w : spare k e) (nd : (members rs).Nodup)
    (g : scheduled h P rs) :
    ∃ Q, Quiet h Q ∧ Leaves P Q (members rs) ∧ Given h Q (assigned rs) ∧
      (∀ r ∈ rs, reduce N (Q r.2 r.2)=1) ∧
      Pass e (members rs) P Q (starts N k e P rs) (terms h e k (assigned rs)) := by
  induction rs generalizing P with
  | nil =>
    exact ⟨P,v,Leaves.refl _ _,fun _ t => (List.not_mem_nil t).elim,by simp,
      Pass.refl e [] P 1⟩
  | cons r rs ih =>
    rw [members_cons,List.nodup_append'] at nd
    obtain ⟨u,z⟩ := g r (by simp)
    obtain ⟨Q,t,y,b,j,a⟩ := extract_one v w nd.1 z u
    have d := nd.2.2
    obtain ⟨D,t',y',b',j',a'⟩ := ih t nd.2.1 (g.tail d y)
    refine ⟨D,t',?_,?_,?_,combine_blocks w d y a a'⟩
    · rw [members_cons]
      exact (y.mono (List.subset_append_left _ _)).join (y'.mono (List.subset_append_right _ _))
    · rw [assigned_cons]
      exact (y'.given b (fun _ q => d (loop_in (r:=r) q))).append b'
    intro x i
    rcases List.mem_cons.mp i with rfl|l
    · rw [y'.same _ (d (last_mem _ _)),j]
    exact j' _ l

end WilliamsSSE.Paper.Transport
end
