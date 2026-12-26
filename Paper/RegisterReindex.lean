import Paper.RegisterCertify

/-! # Polynomially sized general index types -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {I J K L : X → Type} {r s : X → ℤ}
  {U V : ∀ x, Matrix (I x) (J x) ℤ} {W : ∀ x, Matrix (J x) (K x) ℤ}

open Filter

theorem Brief.ite {P : X → Prop} [DecidablePred P] (a : Brief Γ r) (b : Brief Γ s) :
    Brief Γ (fun x => if P x then r x else s x) := by
  unfold Brief at *
  filter_upwards [a,b,Badge.test Γ P] with _ v w t
  exact Signed.choose t v w

theorem Brief.prod {u : ∀ x, Fin (n x) → ℤ} (p : Short Γ n)
    (h : Brief (positions Γ n) (fun z => u z.1 z.2)) :
    Brief Γ (fun x => ∏ i, u x i) := by
  unfold Brief
  filter_upwards [Badge.short p,pack p h] with _ q t
  refine Signed.prodFin q ?_
  intro Y Δ v i k
  exact (t q).pull (v.item q k.can fun y => (i y).isLt)

abbrev Few (Γ : View X) (I : X → Type) [∀ x, Fintype (I x)] :=
  Short Γ (fun x => Fintype.card (I x))

theorem Brief.sumAny [∀ x, Fintype (I x)] {u : ∀ x, I x → ℤ}
    (p : Few Γ I)
    (h : ∀ {Y : Type} (v : Y → X) (i : ∀ y, I (v y)),
      Brief (Γ.after v) (fun y => u (v y) (i y))) :
    Brief Γ (fun x => ∑ i, u x i) := by
  let k (x : X) := (Fintype.equivFin (I x)).symm
  refine (Brief.sum (u:=fun x j => u x (k x j)) p
    (h (Sigma.fst : Positions (fun x => Fintype.card (I x)) → X) (fun z => k z.1 z.2))).congr ?_
  exact fun x => Equiv.sum_comp (k x) (u x)

def Stored (Γ : View X) {I J : X → Type} (A : ∀ x, Matrix (I x) (J x) ℤ) : Prop :=
  ∀ ⦃Y : Type⦄ (v : Y → X) (i : ∀ y, I (v y)) (j : ∀ y, J (v y)),
    Brief (Γ.after v) (fun y => A (v y) (i y) (j y))

theorem Stored.get (p : Stored Γ U) (i : ∀ x, I x) (j : ∀ x, J x) :
    Brief Γ (fun x => U x (i x) (j x)) := p id i j

theorem Stored.after (p : Stored Γ U) (v : Y → X) :
    Stored (Γ.after v) (fun y => U (v y)) :=
  fun _ w i j => p (v ∘ w) i j

theorem Stored.congr (p : Stored Γ U) (h : ∀ x, U x=V x) : Stored Γ V := funext h ▸ p

theorem Stored.small (t : Small Γ.size a) (h : ∀ x i j, (U x i j).natAbs ≤ a x) :
    Stored Γ U := fun _ v i j => .small ((t.after v).mono fun y => h _ (i y) (j y))

theorem Stored.submatrix (p : Stored Γ U) (i : ∀ x, K x → I x) (j : ∀ x, L x → J x) :
    Stored Γ (fun x => (U x).submatrix (i x) (j x)) :=
  fun _ v r s => p v (fun y => i (v y) (r y)) (fun y => j (v y) (s y))

end WilliamsSSE.Paper.Machine
end
