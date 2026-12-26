import Paper.TriangleCrossing

/-! # Each entry of the rectangular scan has the stated word interpretation -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.TriangleSymbol
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open WilliamsSSE.Paper.Symbols (ds)
variable {R : Type} [CommRing R] {i j k l : ℕ} {a b c f r s t x y : R}
variable {u v w : Rˣ}

open Scan Layers
variable {N n l : ℕ} {h : 0 < N}

theorem block (h : 0 < N) (A : Matrix (Fin n) (Fin l) ℤ)
    (B : Matrix (Fin l) (Fin n) ℤ) (i : Fin n) (k : Fin l) :
    let F := through (Scan.start N A B i) k.val
    ∃ a d u : (RingAt N)ˣ, (a:RingAt N)=F.a k k ∧ (d:RingAt N)=F.e ∧
      Scan.det (F.a k k) (F.b k) (F.c k) F.e=↑(a*u*d) ∧
      after 0 1 2 a d u (F.b k) (F.c k) =
        (encode h (-reward h F k)).val * before 0 1 2 a d u (F.b k) (F.c k) := by
  intro F
  have g : Good h F k.val := good_through (good_start ..) k.isLt.le
  exact interchange n01 n02 n12 (by rw [g.diag k k le_rfl le_rfl,if_pos rfl])
    (by rw [map_mul,g.col,zero_mul]) g.endpt

end WilliamsSSE.Paper.TriangleSymbol
end
