import Paper.Walk
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Prod

/-!
# Totality and ordering of the enrollment choices

An odd dot product rules out two constant vectors in even dimension.
Removing the inverse of the last move leaves at least d − 2 choices.
-/
set_option autoImplicit false
namespace SSEID.Enrollment

variable {d : ℕ}

def Move.coords (d : ℕ) : Move d ≃ Bool × Fin d × Fin d where
  toFun e := (e.neg, e.i, e.j)
  invFun a := ⟨a.1,a.2.1,a.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (Move d) := Fintype.ofEquiv _ (Move.coords d).symm

def Move.key (e : Move d) : Bool ×ₗ Fin d ×ₗ Fin d :=
  toLex (e.neg, toLex (e.i,e.j))

theorem Move.key_injective : Function.Injective (Move.key (d:=d)) := by
  intro e f h
  exact (Move.coords d).injective (congrArg
    (fun v : Bool ×ₗ Fin d ×ₗ Fin d => ((ofLex v).1, ofLex (ofLex v).2)) h)

instance : LinearOrder (Move d) := LinearOrder.lift' Move.key Move.key_injective

namespace State

def choices (s : State d) : Finset (Move d) := Finset.univ.filter s.eligible

theorem choice_iff (s : State d) (e : Move d) : e ∈ s.choices ↔ s.eligible e :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ e))

def score (s : State d) (neg : Bool) (j : Fin d) :=
  if neg then -s.v j else s.u j

theorem score_iff (s : State d) (e : Move d) :
    e ∈ s.choices ↔ s.score e.neg e.j < s.score e.neg e.i := by
  rw [choice_iff]
  have h : s.score e.neg e.j < s.score e.neg e.i → e.i ≠ e.j := by
    intro hl he
    rw [he] at hl
    exact (lt_irrefl _ hl)
  rw [← and_iff_right_of_imp h]
  unfold eligible score
  cases e.neg <;> simp

theorem upper (s : State d) : s.choices.card ≤ 2 * d * (d-1) := by
  let f : Bool × Fin d → Move d := fun p => ⟨p.1,p.2,p.2⟩
  have hf : Function.Injective f := by
    intro a b h
    exact congrArg (fun e => (e.neg,e.i)) h
  have sub : s.choices ⊆ Finset.univ \ Finset.univ.image f := by
    intro e he
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rintro hx
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hx
    exact ((s.choice_iff _).mp he).1 rfl
  have h := Finset.card_le_card sub
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_image_of_injective _ hf,
      Finset.card_univ, Finset.card_univ, Fintype.card_congr (Move.coords d)] at h
  simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
  rwa [Nat.mul_sub, Nat.mul_one, Nat.mul_assoc]

private theorem across (s : State d) (b : Bool) (i j : Fin d)
    (hne : s.score b i ≠ s.score b j) : d - 1 ≤ s.choices.card := by
  let V := Finset.univ.filter (fun k => s.score b k = s.score b i)
  have hi : i ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hj : j ∉ V := fun h => hne (Finset.mem_filter.mp h).2.symm
  have hpos : 0 < V.card := Finset.card_pos.mpr ⟨_,hi⟩
  have hlt := Finset.card_lt_univ_of_notMem hj
  rw [Fintype.card_fin] at hlt
  let guide (a : Fin d × Fin d) : Move d :=
    if s.score b a.1 < s.score b a.2 then ⟨b,a.2,a.1⟩ else ⟨b,a.1,a.2⟩
  have image : Set.MapsTo guide ↑(V ×ˢ Vᶜ) ↑s.choices := by
    intro a ha
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ha
    have hv := (Finset.mem_filter.mp h₁).2
    have hn : s.score b a.2 ≠ s.score b i := fun h =>
      Finset.mem_compl.mp h₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    rw [Finset.mem_coe, score_iff]
    unfold guide
    split <;> dsimp <;> omega
  have inj : Set.InjOn guide ↑(V ×ˢ Vᶜ) := by
    intro a ha c hc he
    obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp ha
    obtain ⟨h₃,h₄⟩ := Finset.mem_product.mp hc
    have ne : a.1 ≠ c.2 := by
      intro h
      exact Finset.mem_compl.mp h₄ (h ▸ h₁)
    unfold guide at he
    split at he <;> split at he <;> simp only [Move.mk.injEq] at he
    · exact Prod.ext he.2.2 he.2.1
    · exact False.elim (ne he.2.2)
    · exact False.elim (ne he.2.1)
    · exact Prod.ext he.2.1 he.2.2
  have hh := Finset.card_le_card_of_injOn guide image inj
  rw [Finset.card_product, Finset.card_compl, Fintype.card_fin] at hh
  have hh₁ : 1 ≤ V.card := hpos
  have hh₂ : 1 ≤ d - V.card := by omega
  have haux : V.card + (d - V.card) ≤ V.card * (d - V.card) + 1 := by
    nlinarith [Nat.mul_le_mul hh₁ hh₂, Nat.sub_add_cancel hh₁, Nat.sub_add_cancel hh₂,
      Nat.zero_le ((V.card - 1) * ((d-V.card) - 1))]
  omega

def odd (s : State d) : Prop := (s.v ⬝ᵥ s.u) % 2 = 1

theorem lower {p : Params} (s : State p.d) (ho : s.odd) :
    p.d - 1 ≤ s.choices.card := by
  by_cases h : ∃ b i j, s.score b i ≠ s.score b j
  · obtain ⟨b,i,j,hne⟩ := h
    exact s.across b i j hne
  · push Not at h
    let i : Fin p.d := ⟨0,p.d_pos⟩
    have hu : ∀ j, s.u j = s.u i := fun j => h false j i
    have hv : ∀ j, s.v j = s.v i := fun j => neg_injective (h true j i)
    have heq : s.v ⬝ᵥ s.u = 2 * (((p.lam:ℤ)+1) * (s.v i * s.u i)) := by
      unfold dotProduct
      rw [Finset.sum_congr rfl (g:=fun _ => s.v i * s.u i)
        (fun j _ => congrArg₂ (· * ·) (hv j) (hu j)), Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hc : (p.d : ℤ) = 2 * ((p.lam:ℤ) + 1) := by
        unfold Params.d
        push_cast
        ring
      rw [hc, mul_assoc]
    unfold odd at ho
    rw [heq] at ho
    omega

def permitted (s : State d) (prev : Option (Move d)) : Finset (Move d) :=
  match prev with
  | none => s.choices
  | some e => s.choices.erase e.flip

def menu (s : State d) (prev : Option (Move d)) : List (Move d) :=
  (s.permitted prev).sort (· ≤ ·)

theorem menu_size {p : Params} (s : State p.d) (ho : s.odd) (prev : Option (Move p.d)) :
    p.d - 2 ≤ (s.menu prev).length ∧ (s.menu prev).length ≤ 2 * p.d * (p.d-1) := by
  have hl := lower (p:=p) s ho
  have hu := s.upper
  rw [menu, Finset.length_sort]
  cases prev with
  | none => rw [permitted]; omega
  | some e =>
    rw [permitted, Finset.card_erase_eq_ite]
    split <;> omega

theorem mem_menu (s : State d) (prev : Option (Move d)) (e : Move d) :
    e ∈ s.menu prev ↔ s.eligible e ∧ some e ≠ prev.map Move.flip := by
  rw [menu, Finset.mem_sort]
  cases prev <;> simp [permitted, choice_iff, and_comm]

def pick (p : Params) (s : State p.d) (ho : s.odd) (prev : Option (Move p.d))
    (c : Fin (2 ^ p.g)) : Move p.d :=
  (s.menu prev)[c.val % (s.menu prev).length]'(Nat.mod_lt _ (by
    have := p.d_ge
    have := (menu_size (p:=p) s ho prev).1
    omega))

theorem pick_spec (p : Params) (s : State p.d) (ho : s.odd) (prev : Option (Move p.d))
    (c : Fin (2 ^ p.g)) :
    s.eligible (s.pick p ho prev c) ∧ some (s.pick p ho prev c) ≠ prev.map Move.flip :=
  (s.mem_menu prev _).mp (List.getElem_mem _)

theorem pick_surjective (p : Params) (s : State p.d) (ho : s.odd) (prev : Option (Move p.d))
    (e : Move p.d) (h : e ∈ s.menu prev) :
    ∃ c : Fin (2 ^ p.g), s.pick p ho prev c = e := by
  obtain ⟨a,ha,he⟩ := List.mem_iff_getElem.mp h
  have hc : a < 2 ^ p.g := ha.trans_le
    ((menu_size (p:=p) s ho prev).2.trans p.move_capacity)
  refine ⟨⟨a,hc⟩, ?_⟩
  unfold pick
  simpa only [Nat.mod_eq_of_lt ha] using he

end State
end SSEID.Enrollment
