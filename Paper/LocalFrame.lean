import Paper.FrameJoin
import Paper.LocalGraph
import Paper.RouteLength

/-! # Every physical edge has a small rational frame and a small inverse -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}
open WilliamsSSE.Paper.Pivot
variable {a b t k m : ℕ} {A B : Forms.Square n}

def uniform (X : Tuple (Option (Fin s)) n) (i : Fin (s+1)) := X (Fin.cases none some i)

theorem small (u : Forms.Fits N t) (p : Within N A) : Small t A := by
  intro i j
  have b := p i j
  rw [← Int.natCast_natAbs] at b
  exact le_trans (by exact_mod_cast b : (A i j).natAbs ≤ N) u

theorem uniform_small (u : Forms.Fits N t) (p : Vertex N X) :
    ∀ i, Small t (uniform X i) := fun _ => small u (p _)

theorem Direct.low (u : Forms.Fits N t) (v : Forms.Fits d t)
    (p : Direct w d N δ X Y A B) :
    Frames.Low t (rational n A) ∧ Frames.Low t (divide δ B) := by
  have l : δ ≤ 2^t := by
    rcases p.allowed with h|h
    · rw [h];exact Nat.one_le_pow _ _ (by decide)
    rw [h];exact v
  refine ⟨Frames.integral_low (Local.small u p.small),B,(δ:ℤ),by exact_mod_cast p.size.ne',
    Local.small u p.back,by simpa using l,?_⟩
  have j : (δ:ℚ) ≠ 0 := by exact_mod_cast p.size.ne'
  rw [divide,Int.cast_natCast,smul_inv_smul₀ j]
  rfl

theorem Adj.low (u : Forms.Fits N t) (v : Forms.Fits d t) (p : Adj w d N X Y P Q) :
    Frames.Low t P ∧ Frames.Low t Q := by
  rcases p with ⟨_,_,_,h,rfl,rfl⟩|⟨_,_,_,h,rfl,rfl⟩
  · exact h.low u v
  exact (h.low u v).symm

theorem Adj.frame (u : Forms.Fits N t) (v : Forms.Fits d t) (p : Adj w d N X Y P Q) :
    ∃ f : (Mat n)ˣ, (f:Mat n)=P ∧ (↑f⁻¹:Mat n)=Q ∧
      Frames.Through t 1 (uniform X) (uniform Y) f := by
  refine ⟨⟨P,Q,p.iso.left,p.iso.right⟩,rfl,rfl,Frames.Through.edge
    (uniform_small u p.bounds.1) (uniform_small u p.bounds.2) ?_ (p.low u v)⟩
  exact fun i => p.iso.law (Fin.cases (motive:=fun _ => Option (Fin s)) none some i)

end WilliamsSSE.Paper.Local
end
