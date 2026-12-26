import Paper.ReadableCarry

/-! # One bound valid at every position -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
variable {i j : X → ℕ} {S : X → Prop} {u : X → ℕ → ℕ}
open Finset

def Stream (Γ : View X) (a : X → ℕ) (u : X → ℕ → ℕ) : Prop :=
  ∀ ⦃Y : Type⦄ ⦃Δ : View Y⦄ (v : Query Δ Γ) {i : Y → ℕ},
    Can Δ i → (∀ y, i y < a (v y)) → Read Δ (fun y => u (v y) (i y))

theorem Stream.pull (h : Stream Γ a u) (v : Query Δ Γ) :
    Stream Δ (fun y => a (v y)) (fun y => u (v y)) :=
  fun _ _ w _ t r => h (v.comp w) t r

abbrev Positions {X : Type} (a : X → ℕ) := Σ x : X, Fin (a x)

def items (p : Can Γ a) : View (Positions a) :=
  let k : Small (fun z : Positions a => Γ.size z.1) (fun z => z.2.val) :=
    (p.bound.after Sigma.fst).mono fun z => z.2.isLt.le
  ⟨_,_,(Γ.bound.after Sigma.fst).pair k,fun z => Γ.env z.1⟩

def origin (p : Can Γ a) : Query (items p) Γ :=
  ⟨Sigma.fst,fun _ => rfl,
    Can.tag.left.congr fun _ => congrArg Prod.fst (Nat.unpair_pair _ _),0,fun _ => rfl⟩

theorem index (p : Can Γ a) : Can (items p) (fun z => z.2.val) :=
  Can.tag.right.congr fun _ => congrArg Prod.snd (Nat.unpair_pair _ _)

def Query.item (v : Query Δ Γ) (p : Can Γ a) {i : Y → ℕ}
    (k : Can Δ i) (d : ∀ y, i y < a (v y)) : Query Δ (items p) :=
  ⟨fun y => ⟨v y,i y,d y⟩,v.same,v.read.pair k,v.layers,v.scope⟩

theorem Stream.limit (p : Can Γ a) (h : Stream Γ a u) :
    ∃ g, Can Γ g ∧ ∀ x i, i < a x → u x i < 2^g x := by
  obtain ⟨k,t,r⟩ := (h (origin p) (index p) fun z => z.2.isLt).width
  let l (x : X) (i : ℕ) := if d : i < a x then k ⟨x,i,d⟩ else 0
  have b : Scan Γ a l := by
    intro Y Δ v i c d
    exact (t.pull (v.item p c d)).congr fun y => by unfold l;rw [dif_pos (d y)];rfl
  refine ⟨_,p.sum b,fun x i d => ?_⟩
  apply (r ⟨x,i,d⟩).trans_le
  apply Nat.pow_le_pow_right (by decide)
  have z : k ⟨x,i,d⟩ = l x i := by unfold l;rw [dif_pos d]
  exact z.le.trans (single_le_sum (f:=l x) (fun _ _ => Nat.zero_le _) (mem_range.mpr d))

end WilliamsSSE.Paper.Machine
end
