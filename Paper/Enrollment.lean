import Paper.Chains
import Paper.Choices

/-!
# Key generation

A seed is a product of fields with the stated power-of-two capacities.
There is no rejection, fallback key or conditioning on the endpoints.
The two runs use disjoint fields and a common initial state.
-/
set_option autoImplicit false

namespace SSEID.Enrollment
open Matrix

abbrev Field (k : ℕ) := Fin (2 ^ k)
abbrev VectorFields (p : Params) := Fin p.d → Field p.lam
abbrev ErrorFields (p : Params) := Fin p.d → Fin p.d → Field p.lam
abbrev Moves (p : Params) := Fin p.lam → Field p.g

abbrev Seed (p : Params) :=
  VectorFields p × VectorFields p × ErrorFields p × Moves p × Moves p

theorem seed_card (p : Params) : Fintype.card (Seed p) = 2 ^ p.m := by
  simp only [Seed, VectorFields, ErrorFields, Moves, Field, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fin, ← pow_mul, ← pow_add]
  congr 1
  unfold Params.m
  ring

variable {p : Params}

def vectorOf (p : Params) (f : VectorFields p) : Vector p.d :=
  fun i => 2 * ((f i).val : ℤ) + if i.val = 0 then 1 else 2

def initial (p : Params) (r : Seed p) : State p.d where
  u := vectorOf p r.1
  v := vectorOf p r.2.1
  noise := Matrix.of (fun i j => ((r.2.2.1 i j).val : ℤ))

theorem field_lt {k : ℕ} (c : Field k) : (c.val : ℤ) < (2:ℤ)^k := by
  exact_mod_cast c.isLt

theorem vector_initial (p : Params) (f : VectorFields p) :
    vectorBound (vectorOf p f) (vecLimit p 0) := by
  intro i
  have h := field_lt (f i)
  simp only [vectorOf, vecLimit, Nat.add_zero, pow_succ]
  split <;> omega

theorem initial_bounded (p : Params) (r : Seed p) : Bounded p 0 (initial p r) := by
  refine ⟨vector_initial p _, vector_initial p _, ?_⟩
  intro i j
  have hh := field_lt (r.2.2.1 i j)
  simp only [initial, Matrix.of_apply, errLimit, Nat.mul_zero, Nat.add_zero]
  omega

theorem initial_odd (p : Params) (r : Seed p) : (initial p r).odd := by
  let i₀ : Fin p.d := ⟨0,p.d_pos⟩
  let f (i : Fin p.d) := (initial p r).v i * (initial p r).u i
  have hf (i : Fin p.d) : f i % 2 = if i = i₀ then 1 else 0 := by
    have hi : i = i₀ ↔ i.val = 0 := Fin.ext_iff
    simp only [f, initial, vectorOf, hi]
    rw [Int.mul_emod]
    split
    · rw [show (2 * ((r.2.1 i).val : ℤ) + 1) % 2 = 1 by omega,
        show (2 * ((r.1 i).val : ℤ) + 1) % 2 = 1 by omega]
      decide
    · rw [show (2 * ((r.2.1 i).val : ℤ) + 2) % 2 = 0 by omega, zero_mul]
      decide
  change (∑ i, f i) % 2 = 1
  rw [Finset.sum_int_mod]
  simp only [hf, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  decide

theorem State.odd.after {d : ℕ} {s : State d} (ho : s.odd) {e : Move d}
    (he : s.eligible e) : (s.update e).odd := by
  unfold State.odd
  rw [s.dot_update e he]
  exact ho

/-- The first field indexes the current sorted menu. The recursive call
consumes the tail and receives the actual move as the exclusion history. -/
def walk (p : Params) (t : ℕ) (s : State p.d) (ho : s.odd)
    (prev : Option (Move p.d)) (coins : Fin t → Field p.g) :
    State p.d × List (Pair p.d) :=
  match t with
  | 0 => (s,[])
  | n+1 =>
    let e := s.pick p ho prev (coins 0)
    have he := (s.pick_spec p ho prev (coins 0)).1
    let next := walk p n (s.update e) (ho.after he) (some e) (fun i => coins i.succ)
    (next.1, s.factors e p.scale :: next.2)

theorem walk_correct (p : Params) (t : ℕ) (s : State p.d) (ho : s.odd)
    (prev : Option (Move p.d)) (coins : Fin t → Field p.g)
    (a : ℕ) (ha : a + t ≤ p.lam) (hb : Bounded p a s) :
    let out := walk p t s ho prev coins
    Bounded p (a+t) out.1 ∧ out.2.length = t ∧
    Path p.b (natural (s.mat p.scale)) (natural (out.1.mat p.scale)) out.2 := by
  induction t generalizing a s prev with
  | zero => exact ⟨hb,rfl,.nil _⟩
  | succ n ih =>
    let e := s.pick p ho prev (coins 0)
    have he : s.eligible e := (s.pick_spec p ho prev (coins 0)).1
    obtain ⟨b,l,w⟩ := ih (s.update e) (ho.after he) (some e) (fun i => coins i.succ)
      (a+1) (by omega) (hb.update he)
    rw [show a + n.succ = a + 1 + n by omega]
    exact ⟨b,congrArg Nat.succ l,(s.factor_step p (by omega) hb e he).append w⟩

def leftRun (p : Params) (r : Seed p) :=
  walk p p.lam (initial p r) (initial_odd p r) none r.2.2.2.1

def rightRun (p : Params) (r : Seed p) :=
  walk p p.lam (initial p r) (initial_odd p r) none r.2.2.2.2

def word (p : Params) (r : Seed p) : List (Pair p.d) :=
  (leftRun p r).2.reverse.map exchange ++ (rightRun p r).2

def first (p : Params) (r : Seed p) : NSquare p.d :=
  natural ((leftRun p r).1.mat p.scale)

def last (p : Params) (r : Seed p) : NSquare p.d :=
  natural ((rightRun p r).1.mat p.scale)

theorem word_length (p : Params) (r : Seed p) : (word p r).length = p.h + 1 := by
  have hl : (leftRun p r).2.length = p.lam :=
    (walk_correct p p.lam _ (initial_odd p r) none r.2.2.2.1 0 (by omega)
      (initial_bounded p r)).2.1
  have hr : (rightRun p r).2.length = p.lam :=
    (walk_correct p p.lam _ (initial_odd p r) none r.2.2.2.2 0 (by omega)
      (initial_bounded p r)).2.1
  rw [word, List.length_append, List.length_map, List.length_reverse, hl, hr,
    Params.h_succ, Params.steps, two_mul]

def witness (p : Params) (r : Seed p) : Factors p.d p.h :=
  packFactors (word p r) (word_length p r)

def keygen (p : Params) (r : Seed p) : (NSquare p.d × NSquare p.d) × Factors p.d p.h :=
  ((first p r, last p r),witness p r)

def wellFormed {d : ℕ} (b : ℕ) (A : NSquare d) := ∀ i j, 0 < A i j ∧ A i j < 2^b

theorem natural_endpoint {d b : ℕ} {X : Square d} (h : positiveWidth b X) :
    wellFormed b (natural X) := by
  intro i j
  obtain ⟨a,c⟩ := natural_spec h.unsigned i j
  have := (h i j).1
  exact ⟨by omega,c⟩

/-- The sampler always returns positive well-formed public endpoints
and a word of exactly the advertised length and entry width. -/
theorem keygen_correct (p : Params) (r : Seed p) :
    let o := keygen p r
    wellFormed p.b o.1.1 ∧ wellFormed p.b o.1.2 ∧ Chain p.b o.1.1 o.1.2 o.2 := by
  obtain ⟨bl,_,wl⟩ := walk_correct p p.lam _ (initial_odd p r) none r.2.2.2.1 0
    (by omega) (initial_bounded p r)
  obtain ⟨br,_,wr⟩ := walk_correct p p.lam _ (initial_odd p r) none r.2.2.2.2 0
    (by omega) (initial_bounded p r)
  exact ⟨natural_endpoint (bl.mat (by omega)),natural_endpoint (br.mat (by omega)),
    (wl.back.append wr).chain (word_length p r)⟩

theorem keygen_sse (p : Params) (r : Seed p) :
    WilliamsSSE.SSE ⟨p.d,first p r⟩ ⟨p.d,last p r⟩ :=
  (keygen_correct p r).2.2.sse

/-- Every preimage of the public pair supplies a witness for that very pair. -/
theorem preimage_word (p : Params) (r : Seed p) (x : NSquare p.d × NSquare p.d)
    (he : (keygen p r).1 = x) : Chain p.b x.1 x.2 (witness p r) := by
  subst x
  exact (keygen_correct p r).2.2

end SSEID.Enrollment
