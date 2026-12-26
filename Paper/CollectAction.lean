import Paper.CollectCode
import Mathlib.Data.List.GetD

/-! # Finite support of the projected transformation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

def width (t : Token) := max t.1 t.2.1 + 1

def extent (w : Script) := w.foldr (fun t b => max (width t) b) 0

def image (N : ℕ) (w : Script) (u : Vec (RingAt N)) : Vec (RingAt N) :=
  project (run N w) u

variable {i j r N b : ℕ} {a : Terms} {w : Script} {u : Vec (RingAt N)}

theorem sized (h : extent ((i,j,a)::w) ≤ b) :
    i < b ∧ j < b ∧ extent w ≤ b := by
  change max (max i j + 1) (extent w) ≤ b at h
  omega

theorem skip : image N ((i,i,a)::w) u = image N w u := by
  unfold image
  rw [run,diag,one_mul]

theorem change_row (e : i ≠ j) :
    image N ((i,j,a)::w) u i = value N a * image N w u j + image N w u i := by
  unfold image
  rw [run,map_mul,Equiv.Perm.mul_apply,project_root e,transv_eq]

theorem unchanged (e : i ≠ j) (t : i ≠ r) :
    image N ((i,j,a)::w) u r = image N w u r := by
  unfold image
  rw [run,map_mul,Equiv.Perm.mul_apply,project_root e,transv_ne t]

theorem away (h : extent w ≤ r) : image N w u r = u r := by
  induction w with
  | nil => simp [image, run]
  | cons t w ih =>
    obtain ⟨i,j,a⟩ := t
    obtain ⟨hi,_,hw⟩ := sized h
    by_cases e : i = j
    · subst j
      rw [skip,ih hw]
    rw [unchanged e hi.ne,ih hw]

/-- All vectors, including vectors of infinite support, are tested by
the first b unit vectors on the coordinates touched by the word. -/
theorem linear (h : extent w ≤ b) (hr : r < b) :
    image N w u r = ∑ k ∈ Finset.range b, image N w (single k 1) r * u k := by
  induction w generalizing r with
  | nil => simp [image,run,single,hr,ite_mul]
  | cons t w ih =>
    obtain ⟨i,j,a⟩ := t
    obtain ⟨hi,hj,hw⟩ := sized h
    by_cases e : i = j
    · subst j
      simp only [skip]
      exact ih hw hr
    by_cases m : i = r
    · subst r
      simp only [change_row e, add_mul, mul_assoc, Finset.sum_add_distrib]
      rw [ih hw hj, ih hw hi, Finset.mul_sum]
    simp only [unchanged e m]
    exact ih hw hr

theorem fixes_iff (N : ℕ) (w : Script) :
    project (run N w) = 1 ↔
      ∀ k < extent w, ∀ i < extent w, image N w (single k 1) i = single k 1 i := by
  constructor
  · intro h k _ i _
    rw [image,h]
    rfl
  intro t
  ext u i
  change image N w u i = u i
  by_cases hi : i < extent w
  · rw [linear (le_refl (extent w)) hi]
    refine Eq.trans (Finset.sum_congr rfl (fun k hk =>
      congrArg (fun v => v * u k) (t k (Finset.mem_range.mp hk) i hi))) ?_
    simp [single,ite_mul,hi]
  exact away (le_of_not_gt hi)

end WilliamsSSE.Paper.CentralWord
end
