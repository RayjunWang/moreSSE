import Paper.TimeMember

/-! # An explicit oriented word of integral bipartite moves -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Williams Williams.PositiveDelay WilliamsSSE.Bridge Transport Matrix Finset
open WilliamsSSE.Signed (Mat)
namespace Route
variable {N m r l : ℕ} {h : 0 < N} {M : Type} [AddCommGroup M] [Module Bridge.Z M]
  {F : Pivot.Z m m} {G : Pivot.Z l l} {D : Pivot.Z r r} {a₀ : Fin m → M}

structure Letter where
  rows : ℕ
  cols : ℕ
  R : Pivot.Z rows cols
  S : Pivot.Z cols rows
  back : Bool

def Letter.fee (N : ℕ) (s : Letter) :=
  let b := (SG.rule N).cost s.R s.S
  if s.back then -b else b

def Letter.pivotCost (h : 0<N) (s : Letter) :=
  let b := Paper.Scan.total h s.R s.S
  if s.back then -b else b

def fees (N : ℕ) (w : List Letter) := (w.map (Letter.fee N)).sum
def raw (h : 0<N) (w : List Letter) := (w.map (Letter.pivotCost h)).sum

inductive Runs : ∀ {m l : ℕ}, Pivot.Z m m → Pivot.Z l l → List Letter → Prop
  | empty {m : ℕ} (F : Pivot.Z m m) : Runs F F []
  | fwd {m l r : ℕ} (R : Pivot.Z m r) (S : Pivot.Z r m)
      {G : Pivot.Z l l} {w : List Letter} :
      Runs (S*R) G w → Runs (R*S) G (⟨m,r,R,S,false⟩::w)
  | bwd {m l r : ℕ} (R : Pivot.Z r m) (S : Pivot.Z m r)
      {G : Pivot.Z l l} {w : List Letter} :
      Runs (R*S) G w → Runs (S*R) G (⟨r,m,R,S,true⟩::w)

theorem scale_model (u : Model (Bridge.turn F) a₀) :
    Model (Bridge.turn F) ((Polynomial.X:Bridge.Z) • a₀) := by
  constructor
  · intro y
    obtain ⟨v,rfl⟩ := u.spans y
    refine ⟨cm F *ᵥ v,?_⟩
    rw [ev_mul,cols_scaled,turn_iff.mp u.kills]
  intro v
  have w : Marks.ev ((Polynomial.X:Bridge.Z) • a₀) v =
      (Polynomial.X:Bridge.Z) • Marks.ev a₀ v := by
    simp only [Marks.ev,Pi.smul_apply,Finset.smul_sum]
    exact sum_congr rfl fun _ _ => smul_comm ..
  rw [w,← u.exactness v]
  constructor
  · intro e
    apply u.injective
    simp only [e,smul_zero]
  · intro e;rw [e,smul_zero]

theorem backwards (h : 0<N) (R : Pivot.Z r m) (S : Pivot.Z m r)
    (u : Model (Bridge.turn (S*R)) a₀) :
    ∃ c : Fin r → M, Path h M (S*R) (R*S) a₀ c
      (-(Paper.Scan.total h R S)) (-((SG.rule N).cost R S)) := by
  have w := (Path.letter (h:=h) R S (model_swap (scale_model u))).inv
  rw [← cols_mul,← cm_mul,cols_scaled,turn_iff.mp u.kills] at w
  exact ⟨_,w⟩

end Route

end WilliamsSSE.Paper.Fast
end
