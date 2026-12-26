import Paper.RegisterFraction
import Paper.RegisterSpan

/-! # All graph weights fit a small certificate after reduction -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
open Address (Label Node base vertices labels tuple matrix)
variable {s N δ : X → ℕ} {u v : ∀ x, Node (s x) (n x) (N x)}
  {a₀ b₀ : ∀ x, Label (n x) (N x)} {w : ∀ x, Option (Fin (s x)) → ℤ}
variable {z : ∀ x, Ticket (n x) (N x)}
open Filter
variable {o : ∀ x, Node (s x) (n x) (N x)}

theorem Badge.values {A : ∀ x, Numbers (I x)} {g : ∀ x, I x → ℤ}
    (p : Short Γ (fun x => (A x).size)) (l : Small Γ.size b)
    (h : ∀ x i, (g x i).natAbs ≤ b x) :
    ∀ᶠ c : Badge Γ in atTop, ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ c.view)
      {i : ∀ y, I (v y)}, Named Δ (fun y => A (v y)) i → Signed Δ (fun y => g (v y) (i y)) := by
  let d := fun x => (A x).size
  let r (z : Positions d) := g z.1 ((A z.1).key.symm z.2)
  have k : Brief (positions Γ d) r :=
    .small ((l.after Sigma.fst).mono fun _ => h _ _)
  filter_upwards [short p,Brief.pack p k] with c q s
  intro Y Δ v i t
  exact ((s q).pull (v.item q t.can fun y => ((A (v y)).key (i y)).isLt)).congr fun y => by
    change g (v y) ((A (v y)).key.symm ((A (v y)).key (i y))) = _
    rw [Equiv.symm_apply_apply]

structure GraphWidth (Γ : View X) (s n N d : X → ℕ) : Prop where
  dim : Short Γ s
  rank : Short Γ n
  radius : Small Γ.size N
  scale : Small Γ.size d
  pos : ∀ x, 0 < d x

namespace GraphWidth

theorem data (p : GraphWidth Γ s n N d) (w : ∀ x, Option (Fin (s x)) → ℤ) :
    ∀ᶠ c : Badge Γ in atTop, GraphData c.view s n N d w := by
  have h (x) (i) : (Address.reduce (d x) (w x) i).natAbs ≤ d x := by
    have u := Address.digits (p.pos x) (w x) i
    rwa [← Int.natCast_natAbs,Int.ofNat_le] at u
  filter_upwards [Badge.short p.dim,Badge.short p.rank,Badge.available Γ p.radius,
    Badge.available Γ p.scale,Badge.values (A:=fun x => Numbers.option (s x))
      (p.dim.add (.const 1)) p.scale h] with c a b e t u
  exact ⟨a,b,c.power p.dim,c.power p.rank,e,t,u⟩

theorem nodes (p : GraphWidth Γ s n N d) :
    Small Γ.size (fun x => vertices (s x) (n x) (N x)) :=
  ((((Small.const 2).mul p.radius).add (.const 1)).pow
    ((p.rank.mul p.rank).mul (p.dim.add (.const 1))))

theorem index (p : GraphWidth Γ s n N d) (u : ∀ x, Node (s x) (n x) (N x)) :
    ∀ᶠ c : Badge Γ in atTop, Index c.view u :=
  Badge.available Γ (p.nodes.mono fun x => (u x).isLt.le)

theorem name (p : GraphWidth Γ s n N d) (t : ∀ x, Ticket (n x) (N x)) :
    ∀ᶠ c : Badge Γ in atTop, Named c.view (fun x => tickets (n x) (N x)) t := by
  obtain ⟨c,h⟩ := (p.data (fun _ _ => 0)).exists
  have l : Small Γ.size (fun x => (tickets (n x) (N x)).size) := h.count.bound
  exact Badge.available Γ (l.mono fun x => ((tickets (n x) (N x)).key (t x)).isLt.le)

end GraphWidth

end WilliamsSSE.Paper.Machine
end
