import Paper.SignedArithmetic

/-!
# Enrollment states, positivity comparisons and the ordered choice
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Enrollment Matrix
open scoped Classical

def vectorBits (p : ℕ → Params) := zvec (fun n => (p n).d) (fun n => (p n).b)
def noiseBits (p : ℕ → Params) := ztable (fun n => (p n).d) (fun n => (p n).b)
def stateBits (p : ℕ → Params) : Ports (fun n => State (p n).d) :=
  via (pair (vectorBits p) (pair (vectorBits p) (noiseBits p)))
    (fun _ s => (s.u,s.v,s.noise))

variable {p : ℕ → Params} {A : ℕ → Type} {S : Ports A} {j : ℕ → ℕ}
variable {s : ∀ n, A n → State (p n).d}
variable {a : ∀ n, A n → Option (Move (p n).d)}
variable {c : ∀ n, A n → Field (p n).g}

theorem Scale.narrow_state (hp : Scale p) : Narrow (stateBits p) := by
  have h := narrow_zvec hp.d hp.b
  exact (h.duo (h.duo (narrow_ztable hp.d hp.b))).pull _

theorem Gets.firstVec (h : Gets S (stateBits p) s) :
    Gets S (vectorBits p) (fun n x => (s n x).u) :=
  (via_iff.mp h).fst
theorem Gets.secondVec (h : Gets S (stateBits p) s) :
    Gets S (vectorBits p) (fun n x => (s n x).v) :=
  (via_iff.mp h).snd.fst
theorem Gets.noise (h : Gets S (stateBits p) s) :
    Gets S (noiseBits p) (fun n x => (s n x).noise) :=
  (via_iff.mp h).snd.snd

theorem range_vec {p : Params} {j : ℕ} {u : Enrollment.Vector p.d} (hj : j ≤ p.lam)
    (h : vectorBound u (vecLimit p j)) (i : Fin p.d) :
    0 ≤ u i ∧ u i < 2^p.b := by
  have := p.pos
  have hlt : p.lam + 1 + j < p.b := by unfold Params.b; omega
  exact ⟨le_trans (by decide) (h i).1,(h i).2.trans_lt
    (pow_lt_pow_right₀ (by decide : (1:ℤ) < 2) hlt)⟩

theorem Gets.eligible (hp : Scale p) (h : Gets S (stateBits p) s)
    (hj : ∀ n, j n ≤ (p n).lam)
    (hb : ∀ n x, Bounded (p n) (j n) (s n x))
    (e : ∀ n, Move (p n).d) :
    Test S (fun n x => (s n x).eligible (e n)) := by
  let i := fun n => (e n).i
  let k := fun n => (e n).j
  have h₁ := (h.secondVec.item i).zlt hp.b (h.secondVec.item k)
    (fun n x => range_vec (hj n) (hb n x).second _)
    (fun n x => range_vec (hj n) (hb n x).second _)
  have h₂ := (h.firstVec.item k).zlt hp.b (h.firstVec.item i)
    (fun n x => range_vec (hj n) (hb n x).first _)
    (fun n x => range_vec (hj n) (hb n x).first _)
  have hc := Test.const (S:=S) fun n => (e n).neg = true
  have hd := Test.const (S:=S) fun n => i n ≠ k n
  apply (hd.and ((hc.and h₁).or (hc.neg.and h₂))).congr
  intro n x
  unfold State.eligible
  by_cases he : (e n).neg = true <;> simp [he,i,k]

theorem Gets.permitted (hp : Scale p) (h : Gets S (stateBits p) s)
    (hj : ∀ n, j n ≤ (p n).lam)
    (hb : ∀ n x, Bounded (p n) (j n) (s n x)) (ha : Gets S (lastMove p) a)
    (e : ∀ n, Move (p n).d) :
    Test S (fun n x => e n ∈ (s n x).permitted (a n x)) := by
  have hf := ha.chooseFrom hp.previous (narrow_indicator hp.previous)
    (f:=fun _ _ x => x.map Move.flip) (fun i => fixed (fun n => (i n).map Move.flip))
  apply ((h.eligible hp hj hb e).and
    (hf.matchesAt (fun n => some (e n))).neg).congr
  intro n x
  have h' := (s n x).mem_menu (a n x) (e n)
  rw [State.menu,Finset.mem_sort] at h'
  simpa only [ne_eq,eq_comm] using h'.symm

theorem Gets.selectMove (hp : Scale p) (h : Gets S (stateBits p) s)
    (hj : ∀ n, j n ≤ (p n).lam)
    (hb : ∀ n x, Bounded (p n) (j n) (s n x)) (ha : Gets S (lastMove p) a)
    (ho : ∀ n x, (s n x).odd) (hc : Gets S (finBits (fun n => (p n).g)) c) :
    Gets S (moving p)
      (fun n x => (s n x).pick (p n) (ho n x) (a n x) (c n x)) :=
  pick hp ho hc (h.permitted hp hj hb ha)

theorem Gets.fromVector (hp : Scale p) {r : ∀ n, A n → VectorFields (p n)}
    (h : Gets S (arr (fun n => Fin (p n).d) (finBits fun n => (p n).lam)) r) :
    Gets S (vectorBits p) (fun n x => vectorOf (p n) (r n x)) := by
  apply array (poly_fin hp.d)
  intro i
  have hh := (via_iff.mp (h.item i)).nresize hp.b (fun _ _ => Fin.isLt _)
  exact zadd hp.b (zmul hp.b (fixed (fun _ => 2)) hh.natInt)
    (fixed (fun n => if (i n).val = 0 then 1 else 2))

theorem Gets.initialState (hp : Scale p) {r : ∀ n, A n → Seed (p n)}
    (h : Gets S (keyBits p) r) :
    Gets S (stateBits p) (fun n x => initial (p n) (r n x)) := by
  apply via_iff.mpr
  apply paired (h.fst.fromVector hp)
  apply paired (h.snd.fst.fromVector hp)
  apply matrix hp.d
  intro i j
  exact ((via_iff.mp ((h.snd.snd.fst.item i).item j)).nresize hp.b
    (fun _ _ => Fin.isLt _)).natInt

end SSEID.Circuit
end
