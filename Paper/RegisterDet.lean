import Paper.RegisterCoeff

/-! # A deterministic polynomial-space determinant procedure -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Finset IntegralDet
variable {m k : X → ℕ} {A : ∀ x, Board (n x)}

theorem Entries.coefficients {i : ∀ x, Fin (n x+1)} (h : Entries Γ A)
    (p : Can Γ n) (t : Small Γ.size fun x => 2^n x)
    (j : Index Γ i) : Signed Γ fun x => front (A x) (n x) (i x) := by
  obtain ⟨b,c,d⟩ := h.width p p
  refine Signed.cells (I:=fun x => Fin (n x+1)) (u:=fun x => front (A x))
    (addr:=fun _ => Fin.val) (D:=fun _ _ _ => True) (f:=i)
    p t (p.add (.lit 1)) (p.coeffWidth c) j.can
    (fun _ => trivial) (fun _ => Fin.val_injective) ?_ ?_
  · exact fun x l r s _ => ⟨r.isLt,front_bound _ r (fun a b => (d x a b).le) s⟩
  intro Y Δ v l r w z g _ prev
  apply Signed.branch w.zero
  · let m := Query.incl Δ fun y => l y = 0
    refine (Signed.choose (z.pull m).zero (.lit 1) (.lit 0)).congr fun y => ?_
    rw [y.property,front_zero]
    rfl
  · let m := Query.incl Δ fun y => l y ≠ 0
    have e (y) : 0 < l (m y) := Nat.pos_of_ne_zero y.property
    have b₀ (y) : l (m y)-1+1 ≤ n (v (m y)) := by
      rw [Nat.sub_add_cancel (e y)];exact g _
    let U y k := item (Machine.leading (A (v (m y))) (b₀ y)) k *
      front (A (v (m y))) (l (m y)-1) (before (r (m y)) k)
    have d₀ : StreamZ (Δ.sub fun y => l y ≠ 0) (fun y => (r (m y)).val+1) U := by
      intro Z Θ u k j _
      have q := (h.pull (v.comp (m.comp u))).leading (fun x => b₀ (u x))
      have a := q.border (n:=fun x => l (m (u x))-1)
        ((w.pull (m.comp u)).sub (.lit 1)) j
      have b := prev (m.comp u) (i:=fun x => before (r (m (u x))) (k x))
        ((z.pull (m.comp u)).sub j) (fun _ => e _) (fun _ => True.intro)
      exact a.mul b
    exact (d₀.sum ((z.pull m).add (.lit 1))).congr fun y =>
      (front_step _ _ (e y) (b₀ y)).symm

theorem Entries.det (h : Entries Γ A)
    (p : Can Γ n) (t : Small Γ.size fun x => 2^n x) :
    Signed Γ fun x => (A x).det := by
  have u := h.coefficients (i:=fun x => Fin.last (n x)) p t p
  refine (p.parity.mul u).congr fun x => ?_
  rw [front_last,← determinant_eq]
  rfl

end WilliamsSSE.Paper.Machine
end
