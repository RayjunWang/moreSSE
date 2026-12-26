import Paper.TriangleRead

/-! # The local pivot formula at all levels and all legal blocks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

open Scan Residues Layers
variable {N : ℕ} {h : 0 < N}

theorem exact_crossing (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    (A D U : (RingAt N)ˣ) (b c : RingAt N)
    (f : aug h (A:RingAt N)=1) (g : aug h (b*c)=0) (w : aug h (D:RingAt N)=1)
    (e : (A:RingAt N)*D-b*c=↑(A*U*D)) :
    after i j k A D U b c =
      (encode h (-crossing h A b c D)).val * before i j k A D U b c := by
  rw [recorded A D U b c f g w e,pivot ij ik jk A D U b c e,assoc]

theorem interchange (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k)
    {a b c d : RingAt N}
    (f : aug h a=1) (g : aug h (b*c)=0) (w : aug h d=1) :
    ∃ A D U : (RingAt N)ˣ, (A:RingAt N)=a ∧ (D:RingAt N)=d ∧
      det a b c d=↑(A*U*D) ∧
      after i j k A D U b c =
        (encode h (-crossing h a b c d)).val * before i j k A D U b c := by
  let A := seriesUnit a f
  let D := seriesUnit d w
  let E := seriesUnit (det a b c d) (h:=h) (by
    rw [det,map_sub,g,map_mul,f,w,mul_one,sub_zero])
  let U := A⁻¹*E*D⁻¹
  have eq : det a b c d=↑(A*U*D) := by
    unfold U
    rw [← mul_assoc A, mul_inv_cancel_left,inv_mul_cancel_right]
    rfl
  exact ⟨A,D,U,rfl,rfl,eq,exact_crossing ij ik jk A D U b c f g w eq⟩

end WilliamsSSE.Paper.TriangleSymbol
end
