import Paper.JourneyIdle

/-! # Reading both oriented labels of the selected path -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m d r k l u v b c h : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {i j : ∀ x, Point (m x) (b x)}

variable {F : ∀ x, Board (m x)} {N : X → ℕ}

namespace Pick

def length (_w : Pick Γ b False F) (x : X) := (keys (m x) (b x)).size
def pts (w : Pick Γ b False F) (x : X) :=
  Machine.position (keys (m x) (b x)) (Edge False) (w.start x) (w.stop x) (w.length x)

theorem time (w : Pick Γ b False F) : Can Γ w.length := w.dim.size w.width

theorem values (w : Pick Γ b False F) (p : Can Γ k) :
    Named Γ (fun x => keys (m x) (b x)) (fun x => w.pts x (k x)) :=
  (w.dim.edges w.width False).position w.time w.time w.first w.last p

theorem path (w : Pick Γ b False F) (x : X) :
    Search.Path (Edge False) (w.length x) (w.start x) (w.stop x) := by
  refine (Search.finite _ ?_).mp (w.reach x)
  rw [Fintype.card_congr (keys (m x) (b x)).key,Fintype.card_fin]
  exact Nat.le_succ _

theorem line (w : Pick Γ b False F) (x : X) (N : ℕ) :
    let a := w.pts x
    let l := w.length x
    Trip (F x) (pad (w.fits x) (w.fits x) (w.matrix x))
      (forward a l) (reverse a l)
      (bill N (north a) (south a) l) (bill N (south a) (north a) l) l := by
  intro a l
  have start : dest (a 0)=F x := w.initial x
  have stop : dest (a l)=pad (w.fits x) (w.fits x) (w.matrix x) :=
    (congrArg dest (position_end (keys (m x) (b x)) _ _ _ (w.path x))).trans (w.final x)
  rw [← start,← stop]
  exact Journey.iterate (fun i h =>
    (position_next (keys (m x) (b x)) _ _ _ (w.path x) h).1)

end Pick

end Journey

end WilliamsSSE.Paper.Machine
end
