import Paper.UpperIndex

/-! # An invariant coordinate summand and the two induced actions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}
open Matrix Finset
variable {I J K : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K] {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}
variable {r : (I ⊕ J) ≃ K} {W : Matrix K K R}
  {P : Matrix I I Z} {Q : Matrix J J Z} {F : Matrix K K Z} {N : ℕ}

def Flags (r : (I ⊕ J) ≃ K) (W : Matrix K K R) (A : Matrix I I R)
    (B : Matrix J J R) := ∃ C : Matrix I J R, W.submatrix r r=fromBlocks A C 0 B

def numbered (r : (I ⊕ J) ≃ K) (e : I ↪ ℕ) (d : J ↪ ℕ) :=
  r.symm.toEmbedding.trans (slots e d)

namespace Flags

theorem map (h : Flags r W A B) (f : R →+* S) :
    Flags r (f.mapMatrix W) (f.mapMatrix A) (f.mapMatrix B) := by
  obtain ⟨C,q⟩ := h
  refine ⟨C.map f,?_⟩
  change f.mapMatrix (W.submatrix r r) = _
  rw [q,graded_map]

omit [DecidableEq K] in
theorem lifts (h : Flags r W A B) (x : Displays e z A) (y' : Displays d y B)
    (b : B.det=1) : ∃ u, Displays (numbered r e d) u W ∧ Over u (pack z y) := by
  obtain ⟨D,p⟩ := inverse_of (b:=1) (A:=B) (by rw [one_mul,b])
  obtain ⟨C,s⟩ := h
  obtain ⟨u,t,o⟩ := display x y' p C
  rw [← s] at t
  exact ⟨u,index_display r t,o⟩

theorem normalize (h : Flags r W A B) (x : Preserves e z A) (y' : Preserves d y B)
    {D : Matrix J J R} (p : D*B=1) :
    ∃ u, Preserves (numbered r e d) u W ∧ Over u (pack z y) := by
  obtain ⟨C,s⟩ := h
  obtain ⟨u,t,o⟩ := Upper.normalizer x y' p C
  rw [← s] at t
  exact ⟨u,index_preserves r t,o⟩

end Flags

end WilliamsSSE.Paper.Upper
end
