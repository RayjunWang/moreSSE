import Paper.RegisterModule

/-! # Taking an exponentially high power of the central action -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Module
variable {E F : X → Type} [∀ x, Ring (E x)] [∀ x, Algebra ℚ (E x)]
  [∀ x, Ring (F x)] [∀ x, Algebra ℚ (F x)]
  {s t r : X → ℕ} {o : ∀ x, Basis (Fin (s x)) ℚ (E x)}
  {b : ∀ x, Basis (Fin (t x)) ℚ (F x)}
  {z w e f : ∀ x, E x} {Λ : ∀ x, Subring (E x)} {Ω : ∀ x, Subring (F x)}
  {π : ∀ x, E x →+* F x}
open WilliamsSSE.Order (part)
variable {c : ∀ x, Basis (Fin (n x)) ℚ (part (e x))}
  {l : ∀ x, Basis (Fin (n x)) ℚ (part (f x))}
  {N M k : X → ℕ} {P : ∀ x, Local.Mat (n x)}

theorem Brief.sumFin {u : ∀ x, Fin (n x) → ℤ} (p : Short Γ n)
    (h : ∀ {Y : Type} (v : Y → X) (i : ∀ y, Fin (n (v y))),
      Brief (Γ.after v) (fun y => u (v y) (i y))) : Brief Γ (fun x => ∑ i, u x i) :=
  .sum p (h (Sigma.fst : Positions n → X) Sigma.snd)

namespace BasisData

theorem value (d : OrderData Γ Λ o) (p : BasisData Γ Λ o e c N)
    (t : Coordinates Γ o z) (m : ∀ x, z x ∈ Λ x) :
    Stored Γ (fun x => Local.value (Local.coeff (o x) (z x)) (Corner.model (o x) (c x))) := by
  intro Y v i j
  simp only [Local.value,Fintype.sum_option,Local.coeff,zero_mul,zero_add,
    Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  apply Brief.sumFin (d.size.after v)
  intro Z w h
  refine ((t.after (v ∘ w)).floor (fun y => d.integral (v (w y))) (fun y => m (v (w y))) h).mul ?_
  apply Brief.small
  apply (p.cap.after (v ∘ w)).mono
  intro y
  have b := (p.basis (v (w y))).action (some (h y)) (i (w y)) (j (w y))
  rwa [← Int.natCast_natAbs,Int.ofNat_le] at b

theorem clock (d : OrderData Γ Λ o) (p : BasisData Γ Λ o e c N)
    (t : Coordinates Γ o z) (m : ∀ x, z x ∈ Λ x) (u : Small Γ.size k) :
    Recorded Γ (fun x => Local.clock (Local.coeff (o x) (z x))
      (Corner.model (o x) (c x))^k x) := by
  simp only [Local.clock,← map_pow]
  exact Recorded.integer ((p.value d t m).pow u (Few.fin p.size))

theorem delayed (d : OrderData Γ Λ o) (a : BasisData Γ Λ o e c N)
    (p : BasisData Γ Λ o f l M) (t : Coordinates Γ o z)
    (m : ∀ x, z x ∈ Λ x) (h : ∀ x y, Commute (z x) y) (u : Small Γ.size k)
    (g : ∀ x, Corner.Pair (Λ x) (z x) (e x) (f x))
    (r : Recorded Γ (fun x => (g x).matrix (c x) (l x))) :
    Coordinates Γ o (fun x => z x^k x * (g x).forward) := by
  have v := (p.clock d t m u).mul r (Few.fin p.size)
  refine (a.image p v).congr fun x => ?_
  change Corner.readFrame _ (c x) (l x)
    (_ * Corner.array (c x) (l x) (g x).src) = _
  rw [Corner.delay (p.basis x).toData (c x) (g x).src (m x) (h x),Corner.read_array]

end BasisData

end WilliamsSSE.Paper.Machine
end
