import Paper.RegisterWallet

/-! # Signed quantities determined by polynomial-width certificates -/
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

def Badge.after (c : Badge Γ) (v : Y → X) : Badge (Γ.after v) :=
  ⟨_,c.small.after v⟩

def Badge.restrict (c : Badge Γ) (v : Y → X) : Query (c.after v).view c.view :=
  ⟨v,fun _ => rfl,Can.tag,0,fun _ => rfl⟩

namespace Brief

theorem after (p : Brief Γ r) (v : Y → X) : Brief (Γ.after v) (fun y => r (v y)) := by
  obtain ⟨b,t⟩ := Filter.Eventually.exists p
  exact onBadge (t.pull (b.restrict v))

theorem congr (h : Brief Γ r) (e : ∀ x, r x=s x) : Brief Γ s := funext e ▸ h

theorem natural (h : Small Γ.size a) : Brief Γ (fun x => (a x : ℤ)) := by
  unfold Brief
  filter_upwards [Badge.available Γ h] with _ t
  exact .natural t.read

theorem small (h : Small Γ.size (fun x => (r x).natAbs)) : Brief Γ r := by
  have v : Small Γ.size (fun x => (r x).toNat) := h.mono fun _ => by omega
  have w : Small Γ.size (fun x => (-r x).toNat) := h.mono fun _ => by omega
  unfold Brief
  filter_upwards [Badge.available Γ v,Badge.available Γ w] with _ a b
  exact ⟨a.read,b.read⟩

theorem lit (z : ℤ) : Brief Γ fun _ => z := small (Small.const _)

theorem add (h : Brief Γ r) (k : Brief Γ s) : Brief Γ (fun x => r x+s x) :=
  (Filter.Eventually.and h k).mono fun _ t => t.1.add t.2

theorem sub (h : Brief Γ r) (k : Brief Γ s) : Brief Γ (fun x => r x-s x) :=
  (Filter.Eventually.and h k).mono fun _ t => t.1.sub t.2

theorem mul (h : Brief Γ r) (k : Brief Γ s) : Brief Γ (fun x => r x*s x) :=
  (Filter.Eventually.and h k).mono fun _ t => t.1.mul t.2

theorem div (h : Brief Γ r) (k : Brief Γ s) : Brief Γ (fun x => r x/s x) :=
  (Filter.Eventually.and h k).mono fun _ t => t.1.div t.2

theorem pow (h : Brief Γ r) (q : Small Γ.size a) : Brief Γ (fun x => r x^a x) :=
  (Filter.Eventually.and h (Badge.available Γ q)).mono fun _ t => t.1.pow t.2

theorem sum {u : ∀ x, Fin (n x) → ℤ} (p : Short Γ n)
    (h : Brief (positions Γ n) (fun z => u z.1 z.2)) :
    Brief Γ (fun x => ∑ i, u x i) := by
  unfold Brief
  filter_upwards [Badge.short p,pack p h] with _ q t
  refine Signed.sumFin q ?_
  intro Y Δ v i k
  exact (t q).pull (v.item q k.can fun y => (i y).isLt)

end Brief

end WilliamsSSE.Paper.Machine
end
