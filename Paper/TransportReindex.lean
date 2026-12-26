import Paper.TransportCost
import Paper.ScanIdentity
import Paper.TransportAligned

/-! # Moving a matrix to fresh slots makes no contribution -/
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

def position (s : m ≤ n) : Fin m ↪ Fin n :=
  ⟨Fin.castLE s,Fin.castLE_injective s⟩

def far (s : d ≤ n) : Fin d ↪ Fin n where
  toFun i := ⟨n-d+i.val,by exact (Nat.add_lt_add_left i.isLt _).trans_eq (Nat.sub_add_cancel s)⟩
  inj' := by intro i j h;exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

theorem split_positions (s : m ≤ n) (t : d ≤ n) (u : m+d ≤ n) :
    Apart (position s) (far t) := by
  intro i j h
  have w : i.val=n-d+j.val := congrArg Fin.val h
  omega

theorem change (h : 0 < N) (t : Model (Bridge.turn B) a₀)
    {Y : Fin m ↪ Fin n} (w : Apart X Y) (kn : k ∉ List.ofFn e) :
    Nonempty (Arrow h e (present X B) (present Y B) (names X a₀) (names Y a₀)
      (norm N k e X B) (norm N k e Y B) 0) := by
  have u : Model (Bridge.turn (1*B)) a₀ := by rw [Matrix.one_mul];exact t
  have z := Nonempty.intro (step h w kn (track (A:=1) (C:=B) u))
  rwa [Matrix.one_mul,Matrix.mul_one,Delay.cols_one,Scan.identity] at z

theorem model_swap (u : Model (Bridge.turn (A*C)) a₀) :
    Model (Bridge.turn (C*A)) (Marks.cols a₀ (cm A)) := by
  apply u.transfer (V:=C) (k:=1)
  · exact Matrix.mul_assoc A C A
  · exact Matrix.mul_assoc C A C
  · rw [pow_one]
  rw [pow_one]

theorem basic (h : 0 < N) (t : Model (Bridge.turn (A*C)) a₀)
    (s : m ≤ n) (r : d ≤ n) (u : m+d ≤ n) (z : d+d ≤ n) (kn : k ∉ List.ofFn e) :
    Nonempty (Arrow h e (present (position s) (A*C)) (present (position r) (C*A))
      (names (position s) a₀) (names (position r) (Marks.cols a₀ (cm A)))
      (norm N k e (position s) (A*C)) (norm N k e (position r) (C*A))
      (Scan.total h A C)) := by
  obtain ⟨p⟩ := change h (model_swap t) (split_positions r r z).symm kn
  simpa only [add_zero] using
    Nonempty.intro ((step h (split_positions s r u) kn (track t)).join p)

end WilliamsSSE.Paper.Transport
end
