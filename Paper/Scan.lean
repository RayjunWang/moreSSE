import Paper.Optional
import Paper.SimCircuit

/-!
# Finite sequential tapes and state machines

This module translates iteration in chronological order to the circuit
unrolling lemma. The construction is valid also at tape length zero.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Protocol
open scoped Classical

variable {X Y : Type} {j : ℕ}
def takeAt (d : X) (t : Fin j → X) (i : ℕ) : X :=
  if h : i < j then t ⟨i,h⟩ else d

def run (step : X → Y → Y) (u : ℕ → X) (y : Y) : ℕ → Y
  | 0 => y
  | i+1 => step (u i) (run step u y i)

theorem run_succ (step : X → Y → Y) (u : ℕ → X) (y : Y) (i : ℕ) :
    run step u y (i+1) = run step (fun k => u (k+1)) (step (u 0) y) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [run,ih]; rfl

def scan (step : X → Y → Y) (d : X) (j : ℕ) (t : Fin j → X) (y : Y) :=
  run step (takeAt d t) y j

theorem scan_succ (step : X → Y → Y) (d : X) (j : ℕ) (t : Fin (j+1) → X) (y : Y) :
    scan step d (j+1) t y = scan step d j (fun i => t i.succ) (step (t 0) y) := by
  have he : (fun k => takeAt d t (k+1)) = takeAt d (fun i : Fin j => t i.succ) := by
    funext k
    unfold takeAt
    by_cases h : k < j
    · rw [dif_pos (Nat.succ_lt_succ h),dif_pos h]
      rfl
    · rw [dif_neg (by omega),dif_neg h]
  rw [scan,scan,run_succ,he]
  have hz : takeAt d t 0 = t 0 := by simp [takeAt]
  rw [hz]

variable {A B C : ℕ → Type} {S : Ports A} {Q : Ports B} {R : Ports C} {m : ℕ → ℕ}

abbrev tape (m : ℕ → ℕ) (Q : Ports B) := arr (fun n => Fin (m n)) Q

theorem Gets.take {f : ∀ n, A n → Fin (m n) → B n}
    (h : Gets S (tape m Q) f) (d : ∀ n, B n) (i : ℕ → ℕ) :
    Gets S Q (fun n x => takeAt (d n) (f n x) (i n)) := by
  have he : Gets (tape m Q) Q (fun n t => takeAt (d n) t (i n)) := by
    refine ⟨_,poly_const 0,fun n => ⟨_,_,.start,le_rfl,?_⟩⟩
    rintro _ ⟨w,hw,rfl⟩
    by_cases hi : i n < m n
    · simp only [takeAt,dif_pos hi]
      exact .inl (Set.mem_iUnion.mpr ⟨⟨_,hi⟩,w,hw,rfl⟩)
    · simp only [takeAt,dif_neg hi]
      exact .inr ⟨w (d n),rfl⟩
  exact he.comp h

theorem Gets.scanTape {u : ∀ n, A n → Fin (m n) → B n} {y : ∀ n, A n → C n}
    (step : ∀ n, A n → B n → C n → C n)
    (hm : Poly m) (d : ∀ n, B n)
    (ht : Gets S (tape m Q) u) (hy : Gets S R y)
    (h : ∀ (T : Ports A), Easy T S → ∀ (b : ∀ n, A n → B n) (c : ∀ n, A n → C n),
       Gets T Q b → Gets T R c → Gets T R (fun n x => step n x (b n x) (c n x))) :
    Gets S R (fun n x => scan (step n x) (d n) (m n) (u n x) (y n x)) := by
  let F := fun n i (x : A n) => run (step n x) (takeAt (d n) (u n x)) (y n x) i
  apply unroll F hm hy
  intro i _
  exact h _ Easy.keep _ _ ((ht.take d i).during Easy.keep) prev

/-- A tape that can be sampled without bias with polynomially many bits.
Its serializer must agree with the input wires of the circuit. -/
def Fair (Q : Ports B) := ∃ w : ℕ → ℕ, Poly w ∧
  ∀ n, ∃ e : B n ≃ Vec (w n), Layout (Q n) e

theorem Fair.product (h : Fair Q) (k : Fair R) : Fair (Circuit.pair Q R) := by
  obtain ⟨w,hw,h⟩ := h
  obtain ⟨v,hv,k⟩ := k
  refine ⟨_,hw.add hv,fun n => ?_⟩
  obtain ⟨e,he⟩ := h n
  obtain ⟨a,ha⟩ := k n
  exact ⟨_,he.prod ha⟩

theorem Fair.table (h : Fair Q) (hm : Poly m) : Fair (tape m Q) := by
  obtain ⟨w,hw,h⟩ := h
  refine ⟨_,hm.mul hw,fun n => ?_⟩
  obtain ⟨e,he⟩ := h n
  exact ⟨_,he.vector (Equiv.refl _)⟩

theorem Fair.raw (hm : Poly m) : Fair (Circuit.raw m) :=
  ⟨_,hm,fun _ => ⟨_,Layout.refl _⟩⟩

theorem fair_label : Fair label := ⟨_,poly_const 2,fun _ => ⟨_,field_layout 2⟩⟩

variable {p : ℕ → Params}
theorem Scale.fair_coins (hp : Scale p) : Fair (Circuit.coins p) :=
  ⟨_,hp.coins,fun n => ⟨_,coins_layout p n⟩⟩

def trial (p : ℕ → Params) := Circuit.pair label (coins p)
def batch (p : ℕ → Params) (m : ℕ → ℕ) := tape m (trial p)
def finalCoins (p : ℕ → Params) (m : ℕ → ℕ) := Circuit.pair (vs p) (tape m label)

theorem Scale.fair_batch (hp : Scale p) (hm : Poly m) : Fair (batch p m) :=
  (fair_label.product hp.fair_coins).table hm
theorem Scale.fair_final (hp : Scale p) (hm : Poly m) : Fair (finalCoins p m) :=
  (Fair.raw hp.verifier).product (fair_label.table hm)

end SSEID.Circuit
end
