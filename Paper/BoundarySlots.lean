import Paper.BoundaryHom
import Paper.Comparison

/-! # Two-slot polynomial representatives of lifted symbols -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Boundary
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Congruence
open Williams.Congruence.Character Williams.Congruence.Slots
open Matrix Polynomial
variable {q k n : ℕ} {l : Fin n ↪ ℕ}
  {z w u v : St (Polynomial ℤ)}
  {A B C D : Matrix (Fin n) (Fin n) (Polynomial ℤ)}
local notation "P" => Polynomial ℤ

def range (q : ℕ) : Subgroup (St (RingAt q)) where
  carrier := {y | ∃ (A : Matrix (Fin 2) (Fin 2) P) (z : St P),
    Displays (names 2) z A ∧ push (Truncation.reduce q) z = y}
  one_mem' := ⟨1,1,.one _,map_one _⟩
  mul_mem' := by
    rintro _ _ ⟨_,z,p,rfl⟩ ⟨_,w,r,rfl⟩
    exact ⟨_,z*w,p.mul r,map_mul _ _ _⟩
  inv_mem' := by
    rintro _ ⟨A,z,p,rfl⟩
    have d := (Transfer.change_ring (Truncation.reduce q) p).1
    exact ⟨A.adjugate,z⁻¹,inv_display p (by rw [adjugate_mul,d,one_smul]),map_inv _ _⟩

theorem entry {i j : Fin 2} (e : i ≠ j) (b : RingAt q) :
    root i.val j.val b ∈ range q := by
  obtain ⟨r,rfl⟩ := PolynomialCase.onto q b
  exact ⟨_,_,Displays.elementary _ e r,push_root _ _ _ _⟩

theorem upper (b : RingAt q) : root 0 1 b ∈ range q :=
  entry (i:=0) (j:=1) (by decide) b

theorem lower (b : RingAt q) : root 1 0 b ∈ range q :=
  entry (i:=1) (j:=0) (by decide) b

theorem exchange (a b : RingAt q) : Layer.swap 0 1 a b ∈ range q :=
  (range q).mul_mem ((range q).mul_mem (upper a) (lower _)) (upper a)

theorem symbol (a b r : RingAt q) : Symbols.ds a b r ∈ range q := by
  refine (range q).mul_mem ?_ ((range q).inv_mem ?_)
  · exact (range q).mul_mem ((range q).mul_mem
      ((range q).mul_mem (lower _) (upper _)) (lower _)) (upper _)
  exact (range q).mul_mem (exchange _ _) (exchange _ _)

end WilliamsSSE.Paper.Boundary
end
