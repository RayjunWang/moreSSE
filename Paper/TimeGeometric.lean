import Paper.TimeSeries

/-! # Loops in truncated rings with automatic reduction modulo the common multiple -/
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

theorem Series.iterate {c : ∀ x, ℕ → RingAt (n x)}
    (d : Brief Γ n) (p : Brief Γ a) (r : Series Γ fun x => c x 0)
    (s : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ},
      Brief Δ l → (∀ y, l y < a (v y)) → Series Δ (fun y => c (v y) (l y)) →
      Series Δ (fun y => c (v y) (l y+1))) :
    Series Γ (fun x => c x (a x)) :=
  Entries.iterate (w:=fun x j => stock (c x j)) p d d r.raw d.cap.length
    (fun _ _ _ => clip_small (cap_pos _) _) fun {_ _} v {_} t h e => s v t h e

theorem Series.pow (p : Series Γ u) (q : Brief Γ m) (d : Brief Γ n) :
    Series Γ fun x => u x ^ m x := by
  refine Series.iterate (c:=fun x j => u x ^ j) d q
    ((one d).congr fun _ => (pow_zero _).symm) ?_
  intro Y Δ v l _ _ e
  exact (e.mul (p.pull v) (d.pull v)).congr fun _ => (pow_succ ..).symm

theorem Series.geo (p : Series Γ u) (q : Brief Γ m) (d : Brief Γ n) :
    Series Γ fun x => geometric (u x) (m x) := by
  refine Series.iterate (c:=fun x j => geometric (u x) j) d q zero ?_
  intro Y Δ v l _ _ e
  have t := d.pull v
  exact (one t).add ((p.pull v).mul e t) t

theorem Series.inverse (p : Series Γ u) (q : Series Γ w) (d : Brief Γ n) :
    Series Γ fun x => inv (u x) (w x) := (p.mul q d).geo d d

theorem Series.plus (p : Series Γ u) (q : Series Γ w) (r : Series Γ t) (d : Brief Γ n) :
    Series Γ fun x => Symbols.plus (t x) (u x) (w x) :=
  p.add (q.mul ((one d).sub (r.mul p d) d) d) d

theorem Series.sumFin {f : ∀ x, Fin (m x) → RingAt (n x)}
    (d : Brief Γ n) (q : Brief Γ m)
    (e : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, Fin (m (v y))},
      Index Δ i → Series Δ (fun y => f (v y) (i y))) :
    Series Γ fun x => ∑ i, f x i := by
  let l := fun x (j : ℕ) => if a : j < m x then f x ⟨j,a⟩ else 0
  have r : Series Γ (fun x => ∑ j ∈ range (m x), l x j) := by
    refine Series.iterate (c:=fun x k => ∑ j ∈ range k, l x j) d q
      (zero.congr fun _ => by simp) ?_
    intro Y Δ v k b a t
    have p : Index Δ (n:=fun y => m (v y)) (fun y => ⟨k y,a y⟩) := b.can
    exact (t.add (e v p) (d.pull v)).congr fun y => by rw [sum_range_succ];simp [l,a y]
  exact r.congr fun x => (sum_fin_eq_sum_range _).symm

end WilliamsSSE.Paper.Fast
end
