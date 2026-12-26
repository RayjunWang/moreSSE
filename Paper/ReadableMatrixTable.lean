import Paper.RegisterAddresses

/-! # Reading entries of a family of matrix products -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix
variable {I : X → Type} {addr : ∀ x, I x → ℕ} {D : ∀ x, ℕ → I x → Prop}
  {u : ∀ x, ℕ → I x → Matrix (Fin (n x)) (Fin (n x)) ℤ} {c : X → ℕ}

def PriorMatrices (Γ : View X) (l : X → ℕ) (D : ∀ x, ℕ → I x → Prop)
    (addr : ∀ x, I x → ℕ) (n : X → ℕ)
    (u : ∀ x, ℕ → I x → Matrix (Fin (n x)) (Fin (n x)) ℤ) :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : ∀ y, I (v y)},
    Can Δ (fun y => addr (v y) (i y)) → (∀ y, 0<l (v y)) →
    (∀ y, D (v y) (l (v y)-1) (i y)) → Entries Δ (fun y => u (v y) (l (v y)-1) (i y))

abbrev Cell (I : Type) (n : ℕ) := I × Fin n × Fin n

def place {K : Type} {m : ℕ} (j : K → ℕ) (i : Cell K m) :=
  Nat.pair (j i.1) (Nat.pair i.2.1.val i.2.2.val)

theorem place_inj {K : Type} {m : ℕ} {j : K → ℕ} (w : Function.Injective j) :
    Function.Injective (place (m:=m) j) := by
  rintro ⟨a,b,c⟩ ⟨d,e,f⟩ h
  simp only [place,Nat.pair_eq_pair] at h
  exact Prod.ext (w h.1) (Prod.ext (Fin.ext h.2.1) (Fin.ext h.2.2))

theorem Entries.cells {f : ∀ x, I x}
    (p : Can Γ a) (t : Small Γ.size fun x => 2^a x) (y : Can Γ n)
    (q : Can Γ b) (r : Can Γ c) (j : Can Γ fun x => addr x (f x))
    (e : ∀ x, D x (a x) (f x)) (inj : ∀ x, Function.Injective (addr x))
    (s : ∀ x l i, l ≤ a x → D x l i → addr x i < b x ∧
      ∀ v w, (u x l i v w).natAbs < 2^c x)
    (h : ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {l : Y → ℕ} {i : ∀ y, I (v y)},
      Can Δ l → Can Δ (fun y => addr (v y) (i y)) →
      (∀ y, l y ≤ a (v y)) → (∀ y, D (v y) (l y) (i y)) →
      PriorMatrices Δ l (fun y => D (v y)) (fun y => addr (v y))
        (fun y => n (v y)) (fun y => u (v y)) →
      Entries Δ (fun y => u (v y) (l y) (i y))) :
    Entries Γ (fun x => u x (a x) (f x)) := by
  intro Y Δ v i k i₀ k₀
  let H := fun y => Cell (I (v y)) (n (v y))
  let F (z : Y) : H z := (f (v z),i z,k z)
  let W (z : Y) := place (m:=n (v z)) (addr (v z))
  refine Signed.cells (f:=F) (addr:=W) (I:=H)
    (u:=fun z l o => u (v z) l o.1 o.2.1 o.2.2)
    (D:=fun z l o => D (v z) l o.1)
    (p.pull v) (t.pull v) (q.pair (y.pair y) |>.add (.lit 1) |>.pull v) (r.pull v)
    ((j.pull v).pair (i₀.can.pair k₀.can)) (fun _ => e _) (fun _ => place_inj (inj _)) ?_ ?_
  · rintro z l ⟨o,i,k⟩ g d
    obtain ⟨w,l₀⟩ := s _ _ _ g d
    have b := pair_le i.isLt k.isLt
    refine ⟨Nat.lt_succ_of_le ?_,l₀ _ _⟩
    exact (Nat.pair_lt_pair_left _ w).le.trans
      (b.eq_or_lt.elim (fun e => e ▸ le_rfl) fun t => (Nat.pair_lt_pair_right _ t).le)
  intro Z Θ w l o l₀ m g d prev
  have h₁ : Can Θ (fun z => addr (v (w z)) (o z).1) :=
    m.left.congr fun z => congrArg Prod.fst (Nat.unpair_pair _ _)
  have h₂ : Can Θ (fun z => Nat.pair (o z).2.1.val (o z).2.2.val) :=
    m.right.congr fun z => congrArg Prod.snd (Nat.unpair_pair _ _)
  have r₁ : Index Θ (n:=fun z => n (v (w z))) (fun z => (o z).2.1) :=
    h₂.left.congr fun z => congrArg Prod.fst (Nat.unpair_pair _ _)
  have r₂ : Index Θ (n:=fun z => n (v (w z))) (fun z => (o z).2.2) :=
    h₂.right.congr fun z => congrArg Prod.snd (Nat.unpair_pair _ _)
  apply Entries.get (h (v.comp w) (i:=fun z => (o z).1) l₀ h₁ g d ?_) r₁ r₂
  intro S Ξ u₀ b t₁ t₂ t₃ T Ψ v₀ r s r₀ s₀
  exact prev (u₀.comp v₀) (i:=fun a => (b (v₀ a),r a,s a))
    ((t₁.pull v₀).pair (r₀.can.pair s₀.can)) (fun _ => t₂ _) (fun _ => t₃ _)

end WilliamsSSE.Paper.Machine
end
