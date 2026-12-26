import Paper.SamplerState

/-!
# Polynomial circuits for both orientations of a sampler step
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Enrollment Matrix
open scoped Classical

variable {p : ℕ → Params} {A : ℕ → Type} {S : Ports A}
variable {s : ∀ n, A n → State (p n).d} {e : ∀ n, A n → Move (p n).d}

def naturalSquare (p : ℕ → Params) : Ports (fun n => NSquare (p n).d) :=
  via (square p) (fun _ M i j => M i j)
def pairOfFactors (p : ℕ → Params) : Ports (fun n => Pair (p n).d) :=
  arr (fun _ => Bool) (naturalSquare p)

theorem Gets.mat (hp : Scale p) (h : Gets S (stateBits p) s) :
    Gets S (noiseBits p) (fun n x => (s n x).mat (p n).scale) := by
  apply matrix hp.d
  intro i j
  exact zadd hp.b (zmul hp.b (fixed (fun n => ((p n).scale : ℤ)))
    (zmul hp.b (h.firstVec.item i) (h.secondVec.item j))) (h.noise.atZ i j)

theorem Gets.naturalSquare {u : ∀ n, A n → Square (p n).d}
    (hp : Scale p) (h : Gets S (noiseBits p) u)
    (hu : ∀ n x, unsignedWidth (p n).b (u n x)) :
    Gets S (Circuit.naturalSquare p) (fun n x => natural (u n x)) := by
  apply via_iff.mpr
  apply gridOf hp.d
  intro i j
  exact (h.atZ i j).positiveInt fun n x => hu n x (i n) (j n)

theorem Gets.afterLeft (hp : Scale p) (h : Gets S (stateBits p) s)
    (k : ∀ n, Move (p n).d) :
    Gets S (stateBits p) (fun n x => (s n x).left (k n)) := by
  have hl := fixed (S:=S) (Q:=noiseBits p) (fun n => (k n).left)
  exact via_iff.mpr ((hl.mulVec hp.d hp.b h.firstVec).paired
    (h.secondVec.paired (hl.matMul hp.d hp.b h.noise)))

theorem Gets.afterRight (hp : Scale p) (h : Gets S (stateBits p) s)
    (k : ∀ n, Move (p n).d) :
    Gets S (stateBits p) (fun n x => (s n x).right (k n)) := by
  have hr := fixed (S:=S) (Q:=noiseBits p) (fun n => (k n).right)
  exact via_iff.mpr (h.firstVec.paired ((hr.vecMul hp.d hp.b h.secondVec).paired
    (h.noise.matMul hp.d hp.b hr)))

theorem Gets.afterMove (hp : Scale p) (h : Gets S (stateBits p) s)
    (he : Gets S (moving p) e) :
    Gets S (stateBits p) (fun n x => (s n x).update (e n x)) :=
  he.chooseFrom hp.moves hp.narrow_state
    (f:=fun n x k => (s n x).update k)
    (fun k => (h.afterLeft hp k).afterRight hp k)

theorem Gets.Rmatrix (hp : Scale p) (h : Gets S (stateBits p) s)
    (he : Gets S (moving p) e) :
    Gets S (noiseBits p) (fun n x => (s n x).R (e n x) (p n).scale) := by
  apply he.chooseFrom hp.moves (narrow_ztable hp.d hp.b)
    (f:=fun n x k => (s n x).R k (p n).scale)
  intro k
  exact ite (narrow_ztable hp.d hp.b) (Test.const fun n => (k n).neg = true)
    ((h.afterRight hp k).mat hp) (fixed _)

theorem Gets.Smatrix (hp : Scale p) (h : Gets S (stateBits p) s)
    (he : Gets S (moving p) e) :
    Gets S (noiseBits p) (fun n x => (s n x).S (e n x) (p n).scale) := by
  apply he.chooseFrom hp.moves (narrow_ztable hp.d hp.b)
    (f:=fun n x k => (s n x).S k (p n).scale)
  intro k
  exact ite (narrow_ztable hp.d hp.b) (Test.const fun n => (k n).neg = true)
    (fixed _) ((h.afterLeft hp k).mat hp)

theorem Gets.stepFactors (hp : Scale p) (h : Gets S (stateBits p) s)
    (he : Gets S (moving p) e) {j : ℕ → ℕ}
    (hj : ∀ n, j n < (p n).lam) (hb : ∀ n x, Bounded (p n) (j n) (s n x))
    (ok : ∀ n x, (s n x).eligible (e n x)) :
    Gets S (pairOfFactors p) (fun n x => (s n x).factors (e n x) (p n).scale) := by
  apply array (poly_const (Fintype.card Bool))
  intro t
  have hu := ite (narrow_ztable hp.d hp.b) (Test.const (S:=S) fun n => t n = true)
    (h.Smatrix hp he) (h.Rmatrix hp he)
  apply hu.naturalSquare hp
  intro n x
  have hw := (hb n x).factors (ok n x) (hj n)
  split
  · exact hw.2
  · exact hw.1

end SSEID.Circuit
end
