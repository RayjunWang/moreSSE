import Paper.SchurBlock
import Paper.SchurSlices

/-! # Matching a single scan to the unreduced part of the matrix -/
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

variable {F : Board d N}

structure Matches (M : Table (RingAt N)) (q : ℕ) (Y : Fin d → ℕ) (F : Board d N) : Prop where
  ys (i j : Fin d) : M (Y i) (Y j)=F.a i j
  col (i : Fin d) : M (Y i) q=F.b i
  row (i : Fin d) : M q (Y i)=F.c i
  endpt : M q q=F.e

theorem Matches.step (g : Matches M q Y F) (i : Fin d) :
    Matches (eliminate M (Y i)) q Y (Scan.step F i) := by
  constructor <;> intros <;>
    simp only [eliminate,left,Scan.step,g.ys,g.col,g.row,g.endpt]

theorem Matches.valid (g : Matches M q Y F) (i : Fin d) (e : Good h F i.val) :
    Legal h M (Y i) q := by
  constructor
  · rw [g.ys,e.diag i i le_rfl le_rfl,if_pos rfl]
  · rw [g.endpt,e.endpt]
  rw [g.col,map_mul,e.col,zero_mul]

theorem Matches.read (g : Matches M q Y F) (h : 0 < N) (i : Fin d) :
    payment h M (Y i) q=reward h F i := by
  rw [payment,g.ys,g.col,g.row,g.endpt]
  rfl

theorem scan_aux (t : Good h F 0) (e : u+v=d)
    (z : Matches M q Y (through F u)) :
    Ready h q (slots Y u) M ∧
    amount h q (slots Y u) M=tail (fun i => reward h (through F i.val) i) u := by
  induction v generalizing u M with
  | zero =>
    rw [show u=d by omega,slots_end,tail_end,amount,Ready]
    exact ⟨trivial,rfl⟩
  | succ v ih =>
    let i : Fin d := ⟨u,by omega⟩
    have g : Matches (eliminate M (Y i)) q Y (through F (u+1)) := by
      rw [through_succ F (show u < d by omega)]
      exact z.step i
    obtain ⟨a,b⟩ := ih (u:=u+1) (by omega) g
    rw [slots_next Y i,tail_next _ i,Ready,amount,z.read]
    exact ⟨⟨z.valid i (good_through t (by omega)),a⟩,congrArg (_+·) b⟩

theorem scan (t : Good h F 0) (z : Matches M q Y F) :
    Ready h q (List.ofFn Y) M ∧ amount h q (List.ofFn Y) M=score h F := by
  simpa only [slots_zero,tail_start,score] using
    scan_aux (q:=q) (Y:=Y) (M:=M) t (zero_add _) (by rw [through];exact z)

end WilliamsSSE.Paper.SchurLift
end
