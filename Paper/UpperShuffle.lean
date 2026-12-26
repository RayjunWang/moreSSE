import Paper.UpperArithmetic

/-! # Regrouping a padded presentation by the invariant summand -/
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
variable {I J K : Type}    
    {e : I ↪ ℕ} {d : J ↪ ℕ}
  {A : Matrix I I R} {B : Matrix J J R} {C : Matrix I J R}
variable {r : (I ⊕ J) ≃ K} {W : Matrix K K R}
  {P : Matrix I I Z} {Q : Matrix J J Z} {F : Matrix K K Z} {N : ℕ}
variable {A' : Matrix I I R} {B' : Matrix J J R} {W' : Matrix K K R}

def shuffle (r : (I ⊕ J) ≃ K) : ((I ⊕ I) ⊕ (J ⊕ J)) ≃ (K ⊕ K) :=
  (Equiv.sumSumSumComm I I J J).trans (Equiv.sumCongr r r)

theorem Flags.blocks {a b : Matrix I I R} {c d : Matrix J J R} {u v : Matrix K K R}
    (f : Flags r W A B) (g : Flags r W' A' B') (h : Flags r u a c) (t : Flags r v b d) :
    Flags (shuffle r) (fromBlocks W W' u v) (fromBlocks A A' a b) (fromBlocks B B' c d) := by
  obtain ⟨ll,lr,lz⟩ := Flags.entry.mp f
  obtain ⟨rl,rr,rz⟩ := Flags.entry.mp g
  obtain ⟨ul,ur,uz⟩ := Flags.entry.mp h
  obtain ⟨vl,vr,vz⟩ := Flags.entry.mp t
  apply Flags.entry.mpr
  refine ⟨?_,?_,?_⟩
  · rintro (i|i) (j|j)
    · exact ll i j
    · exact rl i j
    · exact ul i j
    exact vl i j
  · rintro (i|i) (j|j)
    · exact lr i j
    · exact rr i j
    · exact ur i j
    exact vr i j
  · rintro (i|i) (j|j)
    · exact lz i j
    · exact rz i j
    · exact uz i j
    exact vz i j

end WilliamsSSE.Paper.Upper
end
