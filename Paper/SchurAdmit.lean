import Paper.SchurDeterminant

/-! # Every ordinary I − tA is admissible, in any ordering -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Williams.Congruence.Slots

def Clean (h : 0 < N) (l : List ℕ) (M : Table (RingAt N)) :=
  ∀ i ∈ l, ∀ j ∈ l, aug h (M i j)=if i=j then 1 else 0

theorem Clean.next (v : Clean h (p::l) M) (w : p ∉ l) :
    Clean h l (eliminate M p) := by
  intro i u j t
  have ip : i ≠ p := fun e => w (e ▸ u)
  rw [eliminate,left,map_sub,map_mul,map_mul,v i (by simp [u]) p (by simp),
    if_neg ip,zero_mul,zero_mul,sub_zero]
  exact v i (by simp [u]) j (by simp [t])

theorem Clean.admits (v : Clean h l M) (nd : l.Nodup) : Admits h l M := by
  induction l generalizing M with
  | nil => trivial
  | cons p l ih =>
    rw [List.nodup_cons] at nd
    rw [Admits]
    exact ⟨by rw [v p (by simp) p (by simp),if_pos rfl],ih (v.next nd.1) nd.2⟩

theorem Clean.invertible {n : ℕ} {X : Fin n → ℕ}
    (g : Clean h (List.ofFn X) M) (e : Function.Injective X) :
    IsUnit (cut M X).det :=
  let t := product_det X (g.admits (List.nodup_ofFn.mpr e))
  ⟨⟨_,_,t,(mul_comm _ _).trans t⟩,rfl⟩

end WilliamsSSE.Paper.SchurLift
end
