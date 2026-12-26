import Paper.TimeBlock

/-! # Representing a bordered Schur matrix uniformly at each pivot -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Williams.Restriction.Truncation Williams.Layer Residues Matrix Finset
variable {m l k : X → ℕ} {u w t : ∀ x, RingAt (n x)} {h : ∀ x, 0 < n x}
  {i : ∀ x, Fin (n x)} {P : X → Prop} {z : X → ℤ}
open WilliamsSSE.Paper.Scan (Board recip good_start start through through_succ reward score total
  crossing legal Good good_through)
variable {F : ∀ x, Board (l x) (n x)} {j : ∀ x, Fin (l x)}
  {R : ∀ x, Pivot.Z (m x) (l x)} {S : ∀ x, Pivot.Z (l x) (m x)}

def rim {L N : ℕ} (f : Fin L → RingAt N) (a : RingAt N) (i : Fin (L+1)) :=
  if e : i.val < L then f ⟨i.val,e⟩ else a

theorem rim_cast {L N : ℕ} (f : Fin L → RingAt N) (a : RingAt N) (i : Fin L) :
    rim f a i.castSucc = f i := by simp [rim]

theorem rim_last {L N : ℕ} (f : Fin L → RingAt N) (a : RingAt N) :
    rim f a (Fin.last L) = a := by simp [rim]

theorem Series.rim {s : ∀ x, Fin (l x) → RingAt (n x)}
    {b : ∀ x, Fin (l x+1)} (c : Brief Γ l) (z : Index Γ b)
    (p : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {j : ∀ y, Fin (l (v y))},
      Index Δ j → Series Δ (fun y => s (v y) (j y)))
    (q : Series Γ u) : Series Γ fun x => rim (s x) (u x) (b x) := by
  apply Series.branch (z.can.lt c.can)
  · let v := Query.incl Γ (fun x => (b x).val < l x)
    have e : Index (Γ.sub fun x => (b x).val < l x) (n:=fun y => l (v y))
        (fun y => ⟨(b (v y)).val,y.property⟩) := z.can.pull v
    exact (p v e).congr fun y => by rw [Fast.rim,dif_pos y.property];rfl
  · exact (q.pull (Query.incl _ _)).congr fun y => by rw [Fast.rim,dif_neg y.property];rfl

def squareBoard {L N : ℕ} (F : Board L N) (i j : Fin (L+1)) :=
  rim (fun u => rim (F.a u) (F.b u) j) (rim F.c F.e j) i

theorem square_step {L N : ℕ} (F : Board L N) (k : Fin L) (i j : Fin (L+1)) :
    squareBoard (Paper.Scan.step F k) i j = squareBoard F i j -
      squareBoard F i k.castSucc * recip (squareBoard F k.castSucc k.castSucc) *
        squareBoard F k.castSucc j := by
  simp only [squareBoard,rim_cast,Paper.Scan.step]
  by_cases a : i.val<L <;> by_cases b : j.val<L <;> simp [rim,a,b]

theorem Series.recip (p : Series Γ u) (d : Brief Γ n) :
    Series Γ fun x => recip (u x) := ((one d).sub p d).geo d d

def Boards (Γ : View X) {l n : X → ℕ} (F : ∀ x, Board (l x) (n x)) :=
  Tiles Γ (fun x => squareBoard (F x))

theorem Boards.raw (p : Boards Γ F) :
    Tiles Γ fun x => squareBoard (F x) := p

theorem Boards.pull (p : Boards Γ F) (v : Query Δ Γ) :
    Boards Δ (fun y => F (v y)) := p.raw.pull v

end WilliamsSSE.Paper.Fast
end
