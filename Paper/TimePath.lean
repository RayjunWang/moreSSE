import Paper.TimeTick
import Paper.TapeOutput

/-! # A time measure for bit machines -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {m d i j k l x y z : ℕ} {s t r : List ℕ} {p q : Cmd}

variable {R : Type} {D : Device R k} {u v w : Point R k}

def Spent (D : Device R k) (d : ℕ) (u v : Point R k) :=
  ∃ t m, t≤d ∧ Track D m t u v

theorem Spent.one (h : D.step u=some v) : Spent D 1 u v := by
  let m := fun w : Point R k => Finset.univ.sup w.2
  have b (w : Point R k) : Within (m w) w :=
    fun i => Finset.le_sup (f:=w.2) (Finset.mem_univ i)
  exact ⟨1,max (m u) (m v),le_rfl,
    .cons (fun i => (b u i).trans (le_max_left ..)) h
      (.nil (fun i => (b v i).trans (le_max_right ..)))⟩

theorem Spent.mono (h : Spent D i u v) (r : i≤d) : Spent D d u v := by
  obtain ⟨t,m,b,e⟩ := h
  exact ⟨_,m,b.trans r,e⟩

theorem Spent.join (h : Spent D i u v) (g : Spent D j v w) :
    Spent D (i+j) u w := by
  obtain ⟨t,m,b,e⟩ := h
  obtain ⟨r,n,c,l⟩ := g
  exact ⟨r+t,m+n,by omega,(e.mono (Nat.le_add_right ..)).join
    (l.mono (Nat.le_add_left ..))⟩

end WilliamsSSE.Paper.Fast
end
