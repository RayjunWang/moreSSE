import Paper.SpectralZero

/-! # The upper rectangle in the stable Steinberg group -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Upper
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Congruence Williams.Congruence.Slots Williams.Congruence.Character
open Williams.Restriction.Truncation WilliamsSSE.Bridge
open WilliamsSSE.Joint (even odd separate pack slots diagBlock)
variable {R S : Type} [CommRing R] [CommRing S] {i j k l : ℕ}
  {z y u v : St R}

inductive Rectangle (s : Set (ℕ × ℕ)) : St R → Prop
  | one : Rectangle s 1
  | elem {i j : ℕ} (h : (i,j) ∈ s) (a : R) : Rectangle s (root (even i) (odd j) a)
  | mul {x y : St R} : Rectangle s x → Rectangle s y → Rectangle s (x*y)

abbrev Cross (u : St R) := Rectangle Set.univ u

namespace Rectangle
variable {s t : Set (ℕ × ℕ)}

theorem mono (h : Rectangle s z) (d : s ⊆ t) : Rectangle t z := by
  induction h with
  | one => exact .one
  | elem e a => exact .elem (d e) a
  | mul _ _ a b => exact a.mul b

theorem finite (h : Rectangle s z) : ∃ f : Finset (ℕ × ℕ), Rectangle (f : Set (ℕ × ℕ)) z := by
  induction h with
  | one => exact ⟨∅,.one⟩
  | @elem i j _ a => exact ⟨{(i,j)},.elem (by simp) a⟩
  | mul _ _ a b =>
    obtain ⟨f,h⟩ := a
    obtain ⟨g,q⟩ := b
    refine ⟨f ∪ g,(h.mono ?_).mul (q.mono ?_)⟩
    · exact fun _ e => Finset.mem_union_left _ e
    exact fun _ e => Finset.mem_union_right _ e

theorem inverse (h : Rectangle s z) : Rectangle s z⁻¹ := by
  induction h with
  | one => rw [inv_one];exact .one
  | @elem i j e a =>
    have w : root (even i) (odd j) (-a) = (root (even i) (odd j) a)⁻¹ :=
      (family R).neg (separate i j) a
    rw [← w]
    exact .elem e _
  | mul _ _ a b => rw [mul_inv_rev];exact b.mul a

theorem comm (h : Rectangle s z) (k l : ℕ) (b : R) :
    Commute z (root (even k) (odd l) b) := by
  induction h with
  | one => exact Commute.one_left _
  | @elem i j _ a =>
    exact (family R).apart (separate i j) (separate k l) (separate i l) (separate k j).symm a b
  | mul _ _ a b => exact a.mul_left b

theorem fixed (h : Rectangle s z) (j : ℕ) (f : Vec R) :
    project z f (odd j) = f (odd j) := by
  induction h generalizing f with
  | one => simp
  | @elem k l e a =>
    rw [project_root (separate _ _),transv_ne (separate _ _)]
  | mul _ _ a b => rw [map_mul,Equiv.Perm.mul_apply,a,b]

end Rectangle

end WilliamsSSE.Paper.Upper
end
