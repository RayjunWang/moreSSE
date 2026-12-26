import Paper.RegisterTest

/-! # Scanning a bounded family -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

open Finset
variable {u : X → ℕ → ℕ} {S : X → ℕ → Prop}

def Scan (Γ : View X) (a : X → ℕ) (u : X → ℕ → ℕ) : Prop :=
  ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
    Can Δ i → (∀ y, i y < a (v y)) → Can Δ (fun y => u (v y) (i y))

def Inspect (Γ : View X) (a : X → ℕ) (S : X → ℕ → Prop) : Prop :=
  ∀ {Y : Type} {Δ : View Y} (v : Query Δ Γ) {i : Y → ℕ},
    Can Δ i → (∀ y, i y < a (v y)) → Test Δ (fun y => S (v y) (i y))

theorem Scan.pull (h : Scan Γ a u) (v : Query Δ Γ) :
    Scan Δ (fun y => a (v y)) (fun y => u (v y)) :=
  fun w _ t r => h (v.comp w) t r

theorem Inspect.pull (h : Inspect Γ a S) (v : Query Δ Γ) :
    Inspect Δ (fun y => a (v y)) (fun y => S (v y)) :=
  fun w _ t r => h (v.comp w) t r

theorem Scan.small (h : Scan Γ a u) (p : Can Γ a) :
    ∃ g, Small Γ.size g ∧ ∀ x i, i < a x → u x i ≤ g x := by
  let Z := Σ x : X, Fin (a x)
  have k : Small (fun z : Z => Γ.size z.1) (fun z => z.2.val) :=
    (p.bound.after Sigma.fst).mono fun z => z.2.isLt.le
  let Θ : View Z := ⟨_,_,(Γ.bound.after Sigma.fst).pair k,fun z => Γ.env z.1⟩
  have t : Can Θ (fun z => Γ.tag z.1) :=
    Can.tag.left.congr fun z => congrArg Prod.fst (Nat.unpair_pair _ _)
  let j : Query Θ Γ := ⟨Sigma.fst,fun _ => rfl,t,0,fun _ => rfl⟩
  have it : Can Θ (fun z => z.2.val) :=
    Can.tag.right.congr fun z => congrArg Prod.snd (Nat.unpair_pair _ _)
  obtain ⟨r,w⟩ := (h j it fun z => z.2.isLt).bound
  exact ⟨_,⟨r,fun _ => le_rfl⟩,fun x i l => w ⟨x,i,l⟩⟩

theorem Can.sum (p : Can Γ a) (h : Scan Γ a u) :
    Can Γ (fun x => ∑ i ∈ range (a x), u x i) := by
  obtain ⟨g,b,c⟩ := h.small p
  refine p.fold (u:=fun x j => ∑ i ∈ range j, u x i)
    ((Can.lit 0).congr fun _ => by simp) ⟨_,p.bound.mul b,?_⟩ ?_
  · intro x i t
    calc
      _ ≤ ∑ _j ∈ range i, g x := sum_le_sum fun j l => c x j ((mem_range.mp l).trans t)
      _ = i * g x := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ t.le
  · intro Y Δ v i k t l
    exact (l.add (h v k t)).congr fun _ => (sum_range_succ ..).symm

theorem Can.some_lt (p : Can Γ a) (h : Inspect Γ a S) :
    Test Γ (fun x => ∃ i < a x, S x i) := by
  have r := p.sum (u:=fun x i => bit (S x i)) fun v _ k t => (h v k t).can
  apply r.zero.not.congr
  intro x
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [mem_range]
  constructor
  · intro e
    by_contra! g
    exact e fun i l => bit_no (g i l)
  · rintro ⟨i,l,e⟩ k
    have := k i l
    rw [bit_yes e] at this
    contradiction

theorem Can.all_lt (p : Can Γ a) (h : Inspect Γ a S) :
    Test Γ (fun x => ∀ i < a x, S x i) :=
  (p.some_lt (S:=fun x i => ¬ S x i) fun v _ k t => (h v k t).not).not.congr
    fun _ => by simp

end WilliamsSSE.Paper.Machine
end
