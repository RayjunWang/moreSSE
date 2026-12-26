import Paper.RegisterCompact

/-! # Products of polynomially many certified matrices -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Filter
variable {m l : X → ℕ} {r s : X → ℤ}
  {A B : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ}
  {C : ∀ x, Matrix (Fin (n x)) (Fin (l x)) ℤ}

namespace Compact
variable {D : ∀ x, Board (n x)}

theorem one : Compact Γ (fun x => (1 : Board (n x))) :=
  Filter.Eventually.of_forall fun _ => Entries.one

theorem det (p : Compact Γ D) (r : Short Γ n) : Brief Γ (fun x => (D x).det) :=
  (Filter.Eventually.and p (Badge.short r)).mono fun _ t => t.1.det t.2 r

theorem adj (p : Compact Γ D) (r : Short Γ n) : Compact Γ (fun x => (D x).adjugate) :=
  (Filter.Eventually.and p (Badge.short r)).mono fun _ t => t.1.adj t.2 r

theorem pow (p : Compact Γ D) (h : Small Γ.size a) (s : Short Γ n) :
    Compact Γ (fun x => (D x)^a x) := by
  unfold Compact at *
  filter_upwards [p,Badge.available Γ h,Badge.short s] with _ t c q
  exact t.pow c q

theorem word {u : ∀ x, ℕ → Board (n x)} (s : Short Γ n) (t : Short Γ a)
    (p : Compact (positions Γ a) (fun z => u z.1 z.2.val)) :
    Compact Γ (fun x => Machine.word (u x) 0 (a x)) := by
  unfold Compact
  filter_upwards [Badge.short t,Badge.short s,pack t p] with _ v h l
  refine Matrices.product v h ?_
  intro Y Δ w k c b
  exact (l v).pull (w.item v c b)

theorem prod {u : ∀ x, List (Board (n x))} (s : Short Γ n)
    (t : Short Γ (fun x => (u x).length))
    (p : Compact (positions Γ (fun x => (u x).length)) (fun z => (u z.1).get z.2)) :
    Compact Γ (fun x => (u x).prod) := by
  let w (x : X) (i : ℕ) := (u x)[i]?.getD 1
  refine (word (u:=w) s t (p.congr ?_)).congr ?_
  · intro z
    simp [w]
  intro x
  apply congrArg List.prod
  apply List.ext_getElem
  · simp
  · intro i h k
    simp [w,List.getElem?_eq_getElem k]

end Compact

end WilliamsSSE.Paper.Machine
end
