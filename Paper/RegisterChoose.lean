import Paper.RegisterFlatten

/-! # Bounded choices with a fixed tie breaking rule -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Finset
variable {r m k d : X → ℕ} {I J : X → Type}
variable {A : ∀ x, Numbers (I x)} {u w : ∀ x, I x} {S : ∀ x, I x → Prop}

theorem Can.existsNames (p : Can Γ fun x => (A x).size)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, I (v y)},
      Named Δ (fun y => A (v y)) i → Test Δ (fun y => S (v y) (i y))) :
    Test Γ (fun x => ∃ i, S x i) := by
  refine (Can.allNames (A:=A) (t:=fun x i => ¬ S x i) p ?_).not.congr fun _ => by simp
  intro Y Δ v i t
  exact (h v t).not

def Numbers.select {V : Type} (A : Numbers V) (x : V) (p : V → Prop) : V := by
  classical
  exact if h : ∃ y, p y then
    Classical.choose (show ∃ y, p y ∧ ∀ z, p z → A.key y ≤ A.key z from by
      have v : ∃ i, ∃ z, p z ∧ (A.key z).val=i := by
        obtain ⟨z,t⟩ := h;exact ⟨_,z,t,rfl⟩
      obtain ⟨y,b,e⟩ := Nat.find_spec v
      exact ⟨y,b,fun z c => Fin.le_def.mpr (e.trans_le (Nat.find_min' v ⟨z,c,rfl⟩))⟩)
    else x

theorem Numbers.select_spec {V : Type} (A : Numbers V) (x : V) {p : V → Prop}
    (h : ∃ y, p y) :
    p (A.select x p) ∧ ∀ z, p z → A.key (A.select x p) ≤ A.key z := by
  classical
  rw [Numbers.select,dif_pos h]
  exact Classical.choose_spec (p:=fun y => p y ∧ ∀ z, p z → A.key y ≤ A.key z) _

theorem Named.select (p : Can Γ fun x => (A x).size) (q : Named Γ A u)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : ∀ y, I (v y)},
      Named Δ (fun y => A (v y)) i → Test Δ (fun y => S (v y) (i y))) :
    Named Γ A (fun x => (A x).select (u x) (S x)) := by
  classical
  apply (Can.existsNames (A:=A) p h).branch
  · let v := Query.incl Γ fun x => ∃ i, S x i
    let R (x) (n : ℕ) := ∃ z, S (v x) z ∧ ((A (v x)).key z).val=n
    refine (p.pull v).least (S:=R) ?_ (fun _ => Fin.isLt _)
      (fun x => ⟨_,((A (v x)).select_spec (u (v x)) x.property).1,rfl⟩) ?_
    · intro Y Δ w i a t
      let j (y) := (A (v (w y))).key.symm ⟨i y,t y⟩
      have e (y) : ((A (v (w y))).key (j y)).val=i y :=
        congrArg Fin.val ((A _).key.apply_symm_apply _)
      refine (h (v.comp w) (i:=j) (a.congr fun y => (e y).symm)).congr
        fun y => ⟨fun b => ⟨_,b,e y⟩,?_⟩
      rintro ⟨z,b,c⟩
      rwa [show j y=z from (A _).key.injective (Fin.ext ((e y).trans c.symm))]
    · rintro x _ ⟨z,b,rfl⟩
      exact ((A (v x)).select_spec _ x.property).2 _ b
  · refine (q.can.pull (Query.incl Γ _)).congr fun x => ?_
    change ((A x).key (u x)).val=((A x).key ((A x).select (u x) (S x))).val
    rw [Numbers.select,dif_neg x.property]

end WilliamsSSE.Paper.Machine
end
