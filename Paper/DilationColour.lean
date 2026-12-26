import Paper.DilationPhase

/-! # A chosen colour rotation and its unambiguous residue -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
open Decoration Orbits
variable {q p r i : ℕ} [NeZero q]

def letters (x : Point d (graph c m)) (t i : Fin d) := (x.val (i+t)).2

theorem letter_add (x : Point d (graph c m)) (s t i : Fin d) :
    letters x (s+t) i = letters x s (i+t) := by
  simp only [letters,add_assoc,add_comm t s]

theorem repeats (x : Point d (graph c m)) (t : Fin d) (e : letters x t = letters x 0)
    (k : ℕ) : letters x (k • t) = letters x 0 := by
  induction k with
  | zero => rw [zero_smul]
  | succ k ih =>
    funext i
    rw [succ_nsmul,letter_add,ih,← letter_add,zero_add,e]

theorem joint (x : Exact d (graph c m)) (t : Fin d)
    (e : letters x.val t = letters x.val 0) :
    d ∣ m.lcm t.val := by
  let n := m.lcm t.val
  have a : m ∣ n := Nat.dvd_lcm_left _ _
  obtain ⟨k,b⟩ : t.val ∣ n := Nat.dvd_lcm_right _ _
  have u : (n:Fin d) = k • t := by rw [b,mul_comm,Nat.cast_mul,Fin.cast_val_eq_self,nsmul_eq_mul]
  apply Fin.natCast_eq_zero.mp
  apply x.property
  intro i
  apply Prod.ext
  · rw [phase_at,Fin.natCast_eq_zero.mpr a,add_zero]
  simpa only [letters,add_zero,← u] using congrFun (repeats x.val t e k) i

theorem difference (x : Exact d (graph c m)) {s t : Fin d}
    (e : letters x.val s = letters x.val t) (pp : Nat.Prime p) (v : q = p^r)
    (a : q ∣ d) (b : ¬q ∣ m) : red a s = red a t := by
  have z : letters x.val (s-t) = letters x.val 0 := by
    funext i
    rw [sub_eq_add_neg,letter_add,e,← letter_add,add_neg_cancel]
  rw [← sub_eq_zero,← map_sub,red_zero]
  rw [v] at a b ⊢
  exact prime_lcm pp (a.trans (joint x _ z)) b

def rotations (x : Point d (graph c m)) := Set.range (letters x)

def pick (s : Set (Fin d → ℕ)) (h : s.Nonempty) := h.some

def start (x : Point d (graph c m)) : Fin d :=
  (Set.Nonempty.some_mem (Set.range_nonempty (letters x))).choose

theorem start_spec (x : Point d (graph c m)) :
    letters x (start x) = pick (rotations x) (Set.range_nonempty _) :=
  (Set.Nonempty.some_mem (Set.range_nonempty (letters x))).choose_spec

theorem matching {x y : Point d (graph c m)} {t : Fin d}
    (e : letters x 0 = letters y t) : letters y (t+start x) = letters y (start y) := by
  have z (s : Fin d) : letters x s = letters y (t+s) := by
    funext i
    rw [← zero_add s,letter_add,e,← letter_add,zero_add]
  have h : rotations x = rotations y := by
    ext f
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨t+s,(z s).symm⟩
    rintro ⟨s,rfl⟩
    exact ⟨s-t,by rw [z,add_sub_cancel]⟩
  rw [← z,start_spec,start_spec]
  congr

end WilliamsSSE.Paper.Dilation
end
