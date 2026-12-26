import Paper.SchurStart

/-! # Summing the actual scans gives the block interchange -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}
open Finset Matrix
variable {n d u v : ℕ} {X : Fin n → ℕ} {Y : Fin d → ℕ}
    {A : Matrix (Fin n) (Fin d) ℤ} {C : Matrix (Fin d) (Fin n) ℤ}

theorem scans_aux (h : 0 < N) (g : Active u X Y A C M) (e : u+v=n) :
    Regular h (List.ofFn Y) (slots X u) M ∧
    bill h (List.ofFn Y) (slots X u) M=tail (fun i => score h (start N A C i)) u := by
  induction v generalizing u M with
  | zero =>
    rw [show u=n by omega,slots_end,tail_end,bill,Regular]
    exact ⟨trivial,rfl⟩
  | succ v ih =>
    let i : Fin n := ⟨u,by omega⟩
    obtain ⟨r,s⟩ := scan (good_start h A C i) (g.agree i)
    obtain ⟨a,b⟩ := ih (u:=u+1) (g.next h i) (by omega)
    rw [slots_next X i,tail_next _ i,Regular,bill,s,b]
    exact ⟨⟨r,a⟩,rfl⟩

theorem scans (h : 0 < N) (g : Active 0 X Y A C M) :
    Regular h (List.ofFn Y) (List.ofFn X) M ∧
      bill h (List.ofFn Y) (List.ofFn X) M=total h A C := by
  simpa only [slots_zero,tail_start,total] using scans_aux h g (zero_add n)

theorem rectangular (h : 0 < N) (g : Active 0 X Y A C M)
    (nd : (List.ofFn X ++ List.ofFn Y).Nodup) (w : k ∉ List.ofFn X ++ List.ofFn Y) :
    lift k (List.ofFn X ++ List.ofFn Y) M =
      (encode h (-total h A C)).val * lift k (List.ofFn Y ++ List.ofFn X) M := by
  obtain ⟨r,s⟩ := scans h g
  rw [block r nd w,s]
  rfl

end WilliamsSSE.Paper.SchurLift
end
