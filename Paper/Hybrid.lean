import Paper.Pair

/-!
# The missing commitment

Each pad test samples an ordinary tuple of round coins but ignores the last
seed. The joint permutation exchanging that seed with a fresh seed justifies
the real hybrid. The argument covers tests that discard an entire trial.
-/
set_option autoImplicit false
namespace SSEID.Protocol
open Game Codec Binding
noncomputable section
open scoped Classical

variable (p : Params) (P : Public p) (G : Generator p) (D : VerifierString p)

def missing (x : Share p) (c : Coins p) (real : Bool) : View p :=
  if real then (openings p x c).2.2.1 else 0

def hybridTest (i : Position) (x : Share p) (T : Frame p → ℚ)
    (real : Bool) (u : Pad p) : ℚ :=
  avg (fun c : Coins p =>
    T (localFrame p P G D i x c (u + toe D (view p (missing p x c real)))))

def swapLast : Equiv.Perm (Seed p × Coins p) where
  toFun a := (a.2.2.2.2,a.2.1,a.2.2.1,a.2.2.2.1,a.1)
  invFun a := (a.2.2.2.2,a.2.1,a.2.2.1,a.2.2.2.1,a.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem hybrid_real (i : Position) (x : Share p) (T : Frame p → ℚ) (r : Bool) :
    avg (fun s => hybridTest p P G D i x T r (G s)) =
    avg (fun c => T (localFrame p P G D i x c
      (commitment p G D (missing p x c r) c.2.2.2))) := by
  let f (a : Seed p × Coins p) :=
    T (localFrame p P G D i x a.2 (G a.1 + toe D (view p (missing p x a.2 r))))
  let g (c : Coins p) := T (localFrame p P G D i x c
      (commitment p G D (missing p x c r) c.2.2.2))
  calc
    _ = avg f := (avg_pair f).symm
    _ = avg (fun a : Seed p × Coins p => g a.2) := by
      exact avg_equiv (swapLast p) _ _ (fun _ => rfl)
    _ = _ := by
      rw [avg_pair]
      exact avg_const (A:=Seed p) (avg g)

theorem hybrid_random (i : Position) (x : Share p) (T : Frame p → ℚ) (r : Bool) :
    avg (hybridTest p P G D i x T r) =
      avg (fun c => avg (fun u => T (localFrame p P G D i x c u))) := by
  unfold hybridTest
  rw [avg_swap]
  apply avg_congr
  intro c
  exact uniform (toe D (view p (missing p x c r))) (fun u => T (localFrame p P G D i x c u))

theorem hybrid_test (i : Position) (x : Share p) (T : Frame p → ℚ)
    (hT : test T) (r : Bool) : test (hybridTest p P G D i x T r) :=
  fun _ => avg_range (fun _ => hT _)

theorem frame_gap (i : Position) (x : Share p) (hx : F p P x = 0) (T : Frame p → ℚ) :
    |avg (fun c => T (honest p P G D x i c)) - avg (fun c => T (simulated p P G D i c))| ≤
      advantage G (hybridTest p P G D i x T true) +
      advantage G (hybridTest p P G D i x T false) := by
  have he : avg (fun c => T (honest p P G D x i c)) =
      avg (fun c => T (localFrame p P G D i x c
        (commitment p G D (missing p x c true) c.2.2.2))) := by
    apply avg_equiv (orient p i x)
    intro c
    rw [honest_rotate]
    rfl
  unfold advantage
  rw [he, hybrid_real, hybrid_real, hybrid_random, hybrid_random,
    ← simulate_change p P G D i x hx T]
  apply gap_triangle (y:=avg (fun c => avg (fun u => T (localFrame p P G D i x c u))))
  · exact le_rfl
  · rw [abs_sub_comm]
    exact le_rfl

end
end SSEID.Protocol
