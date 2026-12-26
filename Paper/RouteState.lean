import Paper.RoutePrescribed

/-! # Short words preserving the value of an action at one point -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Routes
open Relation
variable {G S : Type} [Group G] {σ : G →* Equiv.Perm S}
  {T : Set G} {x y : S} {m : ℕ}

def acts (σ : G →* Equiv.Perm S) (T : Set G) (x y : S) := ∃ u ∈ T, σ u x = y

theorem action_path {v : Equiv.Perm S} (h : v ∈ Submonoid.closure (σ '' T)) (x : S) :
    ReflTransGen (acts σ T) x (v x) := by
  induction h using Submonoid.closure_induction generalizing x with
  | mem y h =>
    obtain ⟨u,t,rfl⟩ := h
    exact .single ⟨u,t,rfl⟩
  | one => exact .refl
  | mul a b _ _ i j => exact (j _).trans (i _)

theorem action_record (h : Search.Path (acts σ T) m x y) :
    ∃ l : List G, (∀ z ∈ l, z ∈ T) ∧ l.length ≤ m ∧ σ l.prod x = y := by
  induction m generalizing y with
  | zero =>
    rw [Search.zero] at h
    exact ⟨[],by simp,le_rfl,by simpa using h⟩
  | succ n ih =>
    obtain ⟨a,r,t⟩ := Search.Path.split (m:=n) (n:=1) h
    obtain ⟨l,w,p,rfl⟩ := ih r
    rcases Search.one.mp t with rfl | ⟨u,hu,rfl⟩
    · exact ⟨l,w,p.trans (Nat.le_succ _),rfl⟩
    exact ⟨u::l,by simpa using And.intro hu w,Nat.succ_le_succ p,by rw [List.prod_cons,map_mul];rfl⟩

theorem action_short [Finite S] {v : Equiv.Perm S}
    (h : v ∈ Submonoid.closure (σ '' T)) (x : S) :
    ∃ l : List G, (∀ z ∈ l, z ∈ T) ∧ l.length < Nat.card S ∧ σ l.prod x = v x := by
  let _ := Fintype.ofFinite S
  have q := Fintype.card_pos_iff.mpr (show Nonempty S from ⟨x⟩)
  obtain ⟨l,r,s,t⟩ := action_record ((Search.finite (Fintype.card S-1) (by omega)).mp
    (action_path h x))
  exact ⟨l,r,by rw [Nat.card_eq_fintype_card];omega,t⟩

end WilliamsSSE.Paper.Routes
