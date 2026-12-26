import Paper.CutRejoin

/-! # A positive row shear at any sufficiently large cut -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Cuts
open Williams Williams.Action Williams.Subdivision Williams.Rounding
open Decoration Matrix PowerSeries Filter
variable {I J Λ : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
  {u v a b n k : ℕ} {o : I → Λ} {c : Λ}
  {F G H : ℕ → Matrix (I ⊕ J) (I ⊕ J) ℕ}
  {U V W Z : Matrix I I S}
local notation "M" => Matrix I I ℕ
local notation "B" => Matrix (I ⊕ J) (I ⊕ J) ℕ
variable {A D P : Chart I J}

theorem row {i j : I} (hij : i ≠ j) (safe : k ≤ a) (d : a ≤ u)
    (x : Tails A u v) (y : Tails D u v) (p : Plus A D (single i j 1) a u v) :
    Carried k o c (cut A u v) (cut D u v) (transvection i j ((X : S)^(a+1))) 1 := by
  let E := single i j (1 : ℕ)
  let P := rest A D a
  have e : E*E=0 := by simp [E,hij.symm]
  have start : Carried k o c (cut A u v) (fun n => cut P u v n + extra P E a u v n)
      (transvection i j ((X : S)^(a+1))) 1 := by
    rw [← p.remove d]
    exact mark_route (cut_finite P u v) hij a safe
  have mid := climb (o:=o) (c:=c) (rest_tails x d D) (safe.trans d) (finite_extra P E a u v)
    (kills_extra P E a u v) (a+1)
  have last := (entrance (o:=o) (c:=c) y (safe.trans d) (a+1)).rev
  have f : (fun n => cut P (u+(a+1)) v n + extra P E a u v n) = cut D (u+(a+1)) v :=
    p.finish e
  rw [← f] at last
  exact (start.then_same mid).then_same last

/-- The high boundary data consist of two eventual equalities. The
low return equation holds coefficient by coefficient without signs. -/
def Admits (A D : Chart I J) (E : M) (a : ℕ) : Prop :=
  ∃ r, ∀ u ≥ r, ∀ v ≥ r, Tails A u v ∧ Tails D u v ∧ Plus A D E a u v

theorem one_row {i j : I} (hij : i ≠ j) (safe : k ≤ a) (p : Admits A D (single i j 1) a) :
    ∀ᶠ n : ℕ in atTop, Carried k o c (cut A n n) (cut D n n)
      (transvection i j ((X : S)^(a+1))) 1 := by
  obtain ⟨r,h⟩ := p
  refine eventually_atTop.2 ⟨r+a,fun n hn => ?_⟩
  obtain ⟨x,y,t⟩ := h n (by omega) n (by omega)
  exact row hij safe (by omega) x y t

end WilliamsSSE.Paper.Cuts
end
