import Paper.ScanHorner

/-! # Exact modulus for the full signed two-rectangle scan -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Scan
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open WilliamsSSE.Paper.Residues
open Williams.Layer Symbols Layers Matrix Finset
open scoped Fin.CommRing Fin.NatCast
variable {N d m n j p q k s r l : ℕ} {R : Type} [CommRing R]
    {x y z t a b : RingAt N} {h : 0 < N}
variable {F : Board l N} {U : RingAt N}

variable {i : Fin N}

theorem StableAt.terminal (g : StableAt h i q) : Terminal i.val q := by
  rintro x ⟨a,rfl⟩
  obtain ⟨P,rfl⟩ := (show Function.Surjective (reduce (i.val+1)) from
    Ideal.Quotient.mk_surjective) a
  let u := P.natDegree
  let w (k : ℕ) := P.coeff (u-k)
  have b : Equivalent q (companion u (fun j => (q : ℤ)*w j))
      (companion u (fun j => (0:ℤ)*w j)) := by
    intro j k
    by_cases e : j.val=u <;> simp [companion,e]
  have c : Equivalent q (1:Matrix (Fin (u+1)) (Fin (u+1)) ℤ) 1 := by
    intro j k;simp
  have f := g b c
  have r : roll N w u = reduce N P := horner P le_rfl
  rw [evaluated,evaluated,roll_multiple,roll_multiple,r,Int.cast_zero,zero_mul,
    digit_zero,Int.cast_natCast,at_tau,map_mul,map_natCast,downgrade_reduce] at f
  exact f

theorem exact_modulus (h : 0 < N) (e : 0 < i.val) :
    StableAt h i q ↔ bound (i.val+1) ∣ q :=
  ⟨fun g => g.terminal.necessary e,fun g => stable (uniform h i g)⟩

theorem common_iff (h : 0 < N) :
    (∀ i : Fin N, StableAt h i q) ↔ common N ∣ q := by
  rw [← Residues.common_iff h]
  refine ⟨fun g i => ?_,fun g i => stable (g i)⟩
  by_cases z : i.val=0
  · apply uniform
    simp [bound,radical,z]
  exact uniform h i ((exact_modulus h (Nat.pos_of_ne_zero z)).mp (g i))


end WilliamsSSE.Paper.Scan
end
