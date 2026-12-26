import Paper.RankSelect
import Paper.BinaryLayout

/-!
# Computing a choice from eligibility flags and the random field
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Enrollment
open scoped Classical

variable {K A B : ℕ → Type} {S : Ports A} {Q : Ports B}
variable {p : ℕ → Params}

theorem Cheap.ofTest {b : ∀ n, A n → Bool}
    (h : Test S (fun n x => b n x = true)) : Cheap S b := by
  apply Cheap.congr h
  intro n x
  simp

theorem Gets.chooseFrom [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]
    {u : ∀ n, A n → K n} {f : ∀ n, A n → K n → B n}
    (hk : Poly (fun n => Fintype.card (K n))) (hq : Narrow Q)
    (hu : Gets S (Circuit.indicator K) u)
    (hf : ∀ i : ∀ n, K n, Gets S Q (fun n x => f n x (i n))) :
    Gets S Q (fun n x => f n x (u n x)) := by
  apply (hq.pull (fun n x => f n x (u n x))).collect
  intro b hb
  have hw (n : ℕ) : ∃ w : Wire (B n), (w ∈ Q n ∨ w = fun _ => false) ∧
      b n = fun x => w (f n x (u n x)) := by
    rcases hb n with ⟨w,hw,he⟩|he
    · exact ⟨w,.inl hw,he.symm⟩
    · exact ⟨_,.inr rfl,he⟩
  choose w hw he using hw
  have h (i : ∀ n, K n) : Cheap S (fun n x => w n (f n x (i n))) := by
    apply (Easy.pair (hf i) (Cheap.const (S:=S) (fun _ => false))).probe
    intro n
    rcases hw n with h|h
    · exact .inl ⟨_,h,rfl⟩
    · rw [h]
      exact .inr rfl
  apply Cheap.ofTest
  apply (Test.some (P:=fun n x i => u n x = i ∧ w n (f n x i) = true)
    hk (fun i => (hu.matchesAt i).and (h i).test)).congr
  intro n x
  simp [he n]

scoped instance moveNonempty (p : Params) : Nonempty (Move p.d) := ⟨⟨false,0,0⟩⟩
def moving (p : ℕ → Params) := indicator (fun n => Move (p n).d)
def lastMove (p : ℕ → Params) := indicator (fun n => Option (Move (p n).d))

theorem Scale.moves (hp : Scale p) :
    Poly (fun n => Fintype.card (Move (p n).d)) := by
  apply ((poly_const 2).mul (hp.d.mul hp.d)).of_bound
  intro n
  rw [Fintype.card_congr (Move.coords _)]
  simp

theorem Scale.previous (hp : Scale p) :
    Poly (fun n => Fintype.card (Option (Move (p n).d))) := by
  simpa only [Fintype.card_option] using hp.moves.add (poly_const 1)

theorem Gets.toPrevious {u : ∀ n, A n → Move (p n).d}
    (hp : Scale p) (hu : Gets S (moving p) u) :
    Gets S (lastMove p) (fun n x => some (u n x)) :=
  hu.chooseFrom hp.moves (narrow_indicator hp.previous)
    (f:=fun _ _ i => some i) (fun i => fixed (fun n => some (i n)))

variable {s : ∀ n, A n → State (p n).d} {a : ∀ n, A n → Option (Move (p n).d)}
variable {c : ∀ n, A n → Field (p n).g}

theorem Gets.pick (hp : Scale p) (ho : ∀ n x, (s n x).odd)
    (hc : Gets S (finBits (fun n => (p n).g)) c)
    (h : ∀ e : ∀ n, Move (p n).d, Test S (fun n x => e n ∈ (s n x).permitted (a n x))) :
    Gets S (moving p)
      (fun n x => (s n x).pick (p n) (ho n x) (a n x) (c n x)) := by
  let w := fun n => (p n).g + 1
  have hw : Poly w := hp.g.add (poly_const 1)
  let v := fun n x => (s n x).permitted (a n x)
  have sz (n : ℕ) (x : A n) := permitted_bounds (p:=p n) (ho n x) (a n x)
  have hv : Gets S (num w) (fun n x => (v n x).card) := count hw hp.moves h
  have hv' (n : ℕ) (x : A n) : 2 * (v n x).card ≤ 2^w n := by
    rw [show w n = (p n).g+1 from rfl,pow_succ,mul_comm]
    exact Nat.mul_le_mul_right 2 (sz n x).2
  have hz (n : ℕ) (x : A n) : (v n x).card < 2^w n := by
    have hpos : 0 < (v n x).card := (sz n x).1
    have := hv' n x
    omega
  have hr := remainder hp.g hw (via_iff.mp hc) hv (fun _ _ => Fin.isLt _)
    (fun n x => (sz n x).1) hv'
  apply indicator hp.moves
  intro e
  have hlt (n : ℕ) (x : A n) : before (v n x) (e n) < 2^w n :=
    lt_of_le_of_lt (Finset.card_filter_le ..) (hz n x)
  have eq := (rank hw hp.moves h e).eqNat hw hr hlt
    (fun n x => (Nat.mod_lt _ (sz n x).1).trans (hz n x))
  exact ((h e).and eq).congr fun n x => (chosen_iff (p:=p n)
    (ho n x) (a n x) (c n x) (e n)).symm

end SSEID.Circuit
end
