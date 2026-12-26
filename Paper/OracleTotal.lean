import Paper.OracleCore

/-! # An explicit Boolean SSE test and its mathematical specification -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Recognize
open Williams Williams.Components Williams.PositiveDelay Williams.StationaryTriangles
open Signed LocalTest Tables Matrix Finset
variable {m n r k d b : ℕ} {A : Mat m m} {B : Mat n n}
  {U : Mat m n} {V : Mat n m}


def pair (A : Mat m m) (B : Mat n n) : Checks.Input :=
  ((m,Checks.flatten A),(n,Checks.flatten B))

def rounds (A : Mat m m) (B : Mat n n) : ℕ :=
  Linear.work (pair A B,Linear.sizes (pair A B))

theorem covers (p : Components.Recurrent A) (q : Components.Recurrent B) :
    LagSearch.Bound A B (rounds A B) := by
  have u : (decode (pair A B).1).2 = A := Checks.rectangle_flatten A
  have v : (decode (pair A B).2).2 = B := Checks.rectangle_flatten B
  have x := Linear.adequate Timing.primitive_realization
    (p:=(pair A B)) (u.symm ▸ p) (Linear.arithmetic _ (u.symm ▸ p) (v.symm ▸ q))
  change LagSearch.Bound (decode (pair A B).1).2 (decode (pair A B).2).2 (rounds A B) at x
  rwa [u,v] at x

theorem trace_same {I J : Type} [Fintype I] [Fintype J]
    {X : Matrix I I ℕ} {Y : Matrix J J ℕ} {T : Matrix I J ℕ}
    (h : Action.Word X Y T) : X.trace = Y.trace := by
  induction h with
  | pair P Q => exact Matrix.trace_mul_comm _ _
  | join _ _ a b => exact a.trans b

def liveTest (A : Mat m m) (B : Mat n n) : Bool :=
  if (Words.initial A B).Nonempty then true
  else if A.trace = B.trace then LagSearch.singleTest oracle A B (rounds A B) else false

theorem live_iff (p : Components.Recurrent A) (q : Components.Recurrent B) :
    liveTest A B = true ↔ Subdivision.SSE A B := by
  rw [liveTest]
  split
  · rename_i h
    obtain ⟨z,t⟩ := h
    exact iff_of_true rfl (pair_to_word (Words.initial_mem.mp t)).sse
  split
  · exact LagSearch.finite_integral_search correct (covers p q)
  · rename_i g
    refine iff_of_false (by decide) ?_
    intro e
    obtain ⟨_,w⟩ := word_of_sse e
    exact g (trace_same w)

def general (A : Mat m m) (B : Mat n n) : Bool :=
  liveTest (core m A).2 (core n B).2

theorem general_iff : general A B = true ↔ Subdivision.SSE A B :=
  (live_iff (core_ok A (Fintype.card_fin _).le).1
    (core_ok B (Fintype.card_fin _).le).1).trans core_iff

theorem general_lengths : general A B = true ↔ ∃ k, Words.Length A B k := by
  rw [general_iff]
  constructor
  · intro h
    obtain ⟨U,p⟩ := word_of_sse h
    obtain ⟨k,V,t⟩ := word_iff.mp p
    exact ⟨k,U,V,t⟩
  · rintro ⟨k,U,V,t⟩
    exact (pair_to_word t).sse

def algorithm (p : Code × Code) : Bool := general (decode p.1).2 (decode p.2).2

theorem algorithm_iff (p : Code × Code) :
    algorithm p = true ↔ SSE (decode p.1) (decode p.2) :=
  general_iff.trans (finite_chain _ _).symm

end WilliamsSSE.Paper.Recognize
