import Paper.DilationGraph
import Paper.OrbitClock

/-! # The commuting phase change preserves each colour -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
open Circuit (next)

def paint (c m : ℕ) : Mat m m := Matrix.of fun i j => if i=j then c else 0

theorem follows {i j : Fin m} {r : ℕ} (h : r < graph c m i j) : i+1=j ∧ r < c := by
  change r < if _ then c else 0 at h
  split at h <;> simp_all

def split (c m : ℕ) [NeZero m] : Packing (graph c m) (next m) (paint c m) :=
  fun i j => Equiv.ofBijective
    (fun x => ⟨j,⟨0,by simp [next,(follows x.isLt).1]⟩,
      ⟨x.val,by simpa [paint] using (follows x.isLt).2⟩⟩)
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨fun x y e => ?_,by
        simp only [Parts,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
        simp [next,paint,graph]⟩
      exact Fin.ext (congrArg (fun z : Parts (next m) (paint c m) i j => z.2.2.val) e))

def merge (c m : ℕ) [NeZero m] : Packing (graph c m) (paint c m) (next m) :=
  fun i j => Equiv.ofBijective
    (fun x => ⟨i,⟨x.val,by simpa [paint] using (follows x.isLt).2⟩,
      ⟨0,by simp [next,(follows x.isLt).1]⟩⟩)
    (by
      apply (Fintype.bijective_iff_injective_and_card _).mpr
      refine ⟨fun x y e => ?_,by
        simp only [Parts,Fintype.card_sigma,Fintype.card_prod,Fintype.card_fin]
        rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
        · simp [next,paint,graph]
        intro r _ e
        simp [paint,Ne.symm e]⟩
      exact Fin.ext (congrArg (fun z : Parts (paint c m) (next m) i j => z.2.1.val) e))

def motion (c m : ℕ) [NeZero m] : Moves (graph c m) (graph c m) :=
  change (split c m) (merge c m)

theorem motion_at (x : Point d (graph c m)) (i : Fin d) :
    ((motion c m d).functor x).val i = ((x.val i).1+1,(x.val i).2) := by
  have e := congrFun ((split c m).pivot_read (merge c m) x) i
  exact Prod.ext ((congrArg Patterns.Edge.src e).trans (follows (x.property i)).1.symm)
    (congrArg Patterns.Edge.a e)

variable {M : Type} [AddCommGroup M] [Module Z M] {g : Fin m → M}

theorem motion_price (p : Model (system c m) g) (b : Model (system c m) (y c • g))
    (N : ℕ) :
    price (SG.rule N) (ints (graph c m)) (ints (graph c m)) (y c • g) g =
      (SG.plan N).price (motion c m) := by
  have t : Raw (graph c m) (graph c m) (next m) (motion c m) := .step _ _
  refine Charge.price_eq ⟨0,ints (next m),by simpa using t.price N,?_⟩ b
  rw [pow_zero,one_smul]
  funext i
  obtain ⟨i,rfl⟩ := (Equiv.addRight (1:Fin m)).surjective i
  change Marks.cols _ _ (i+1) = g (i+1)
  rw [Circuit.successor,Pi.smul_apply,(relation _).mp p.kills]

end WilliamsSSE.Paper.Dilation
end
