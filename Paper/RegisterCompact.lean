import Paper.RegisterBrief
import Paper.RegisterAdjugate

/-! # Reading all entries and forming sums and products -/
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

theorem after (p : Compact Γ A) (v : Y → X) : Compact (Γ.after v) (fun y => A (v y)) := by
  obtain ⟨b,t⟩ := Filter.Eventually.exists p
  exact onBadge (t.pull (b.restrict v))

theorem congr (p : Compact Γ A) (e : ∀ x, A x=B x) : Compact Γ B := funext e ▸ p

theorem get (p : Compact Γ A) (h : Short Γ m) (k : Short Γ n)
    (i : ∀ x, Fin (m x)) (j : ∀ x, Fin (n x)) : Brief Γ (fun x => A x (i x) (j x)) := by
  have a : Short Γ (fun x => (i x).val) := h.mono fun x => (i x).isLt.le
  have b : Short Γ (fun x => (j x).val) := k.mono fun x => (j x).isLt.le
  unfold Compact at p
  unfold Brief
  filter_upwards [p,Badge.short a,Badge.short b] with _ r s t
  exact r.get (i:=i) (j:=j) s t

theorem make (r : Short Γ m) (s : Short Γ n)
    (h : Brief (positions (positions Γ m) (fun z => n z.1))
      (fun z => A z.1.1 z.1.2 z.2)) : Compact Γ A := by
  obtain ⟨b,u,v⟩ := ((Badge.short (s.after (Sigma.fst : Positions m → X))).and
    (Brief.pack (s.after Sigma.fst) h)).exists
  unfold Compact
  filter_upwards [Badge.short r,Badge.short s,Badge.list r b] with d p q t
  apply Entries.fromGrid p q
  let w := Badge.extract (t p)
  let a := q.pull (origin p)
  exact (v u).pull ((w.comp (origin a)).item u (index a) (fun z => z.2.isLt))

theorem small (r : Short Γ m) (s : Short Γ n) (v : Small Γ.size a)
    (h : ∀ x i j, (A x i j).natAbs ≤ a x) : Compact Γ A := by
  refine make r s (Brief.small ?_)
  exact (v.after (fun z : Grid m n => z.1.1)).mono fun z => h _ _ _

theorem add (p : Compact Γ A) (q : Compact Γ B) : Compact Γ (fun x => A x+B x) :=
  (Filter.Eventually.and p q).mono fun _ t => t.1.add t.2

theorem sub (p : Compact Γ A) (q : Compact Γ B) : Compact Γ (fun x => A x-B x) :=
  (Filter.Eventually.and p q).mono fun _ t => t.1.sub t.2

theorem smul (p : Compact Γ A) (q : Brief Γ r) : Compact Γ (fun x => r x • A x) :=
  (Filter.Eventually.and p q).mono fun _ t => t.1.smul t.2

theorem divide (p : Compact Γ A) (q : Brief Γ r) :
    Compact Γ (fun x => (A x).map (fun z => z/r x)) :=
  (Filter.Eventually.and p q).mono fun _ t => t.1.divide t.2

theorem mul (p : Compact Γ A) (q : Compact Γ C) (t : Short Γ n) :
    Compact Γ (fun x => A x*C x) := by
  unfold Compact at *
  filter_upwards [p,q,Badge.short t] with _ u v w
  exact u.mul v w

theorem zero : Compact Γ (fun x => (0 : Matrix (Fin (m x)) (Fin (n x)) ℤ)) :=
  Filter.Eventually.of_forall fun _ => Entries.zero

end Compact

end WilliamsSSE.Paper.Machine
end
