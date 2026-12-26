import Paper.RouteCompress

/-! # A short word in specified lifts, including integral kernel corrections -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Routes
variable {V M : Type} {x y z : V} {a b c d : M} {n : ℕ}
variable {g : List (Link V M)} {e : Link V M}

variable [Monoid M] {m k : ℕ} {G C : Type} [Group G] [Group C]
  {π : G →* M} {σ : G →* C} {u v : G}

variable {T : Set G} {l : List G} {y₀ z₀ : C}
open Relation

def letters (σ : G →* C) (T : Set G) (a b : C) := ∃ u ∈ T, a * σ u = b

theorem forward (σ : G →* C) (h : y₀ ∈ Submonoid.closure (σ '' T)) (a : C) :
    ReflTransGen (letters σ T) a (a*y₀) := by
  induction h using Submonoid.closure_induction generalizing a with
  | mem y h =>
    obtain ⟨u,t,rfl⟩ := h
    exact .single ⟨u,t,rfl⟩
  | one => rw [mul_one]
  | mul x y _ _ i j =>
    rw [← mul_assoc]
    exact (i _).trans (j _)

theorem record (h : Search.Path (letters σ T) m 1 y₀) :
    ∃ l : List G, (∀ x ∈ l, x ∈ T) ∧ l.length ≤ m ∧ σ l.prod = y₀ := by
  induction m generalizing y₀ with
  | zero =>
    rw [Search.zero] at h
    exact ⟨[],by simp,le_rfl,(map_one σ).trans h⟩
  | succ n ih =>
    obtain ⟨a,r,t⟩ := Search.Path.split (m:=n) (n:=1) h
    obtain ⟨l,w,p,rfl⟩ := ih r
    rcases Search.one.mp t with rfl | ⟨u,hu,rfl⟩
    · exact ⟨l,w,p.trans (Nat.le_succ _),rfl⟩
    exact ⟨l++[u],List.forall_mem_append.mpr ⟨w,by simpa using hu⟩,by simpa using Nat.succ_le_succ p,by simp⟩

theorem letters_short [Finite C] (h : y₀ ∈ Submonoid.closure (σ '' T)) :
    ∃ l : List G, (∀ x ∈ l, x ∈ T) ∧ l.length < Nat.card C ∧ σ l.prod = y₀ := by
  let _ := Fintype.ofFinite C
  have e := forward σ h 1
  rw [one_mul] at e
  have q : 0 < Fintype.card C := Fintype.card_pos
  obtain ⟨l,r,s,t⟩ := record ((Search.finite (Fintype.card C-1) (by omega)).mp e)
  exact ⟨l,r,by rw [Nat.card_eq_fintype_card];omega,t⟩

theorem word_cost (p : ∀ u ∈ T, Cost g x k (π u)) (w : ∀ u ∈ l, u ∈ T) :
    Cost g x (l.length*k) (π l.prod) := by
  induction l with
  | nil => rw [List.prod_nil,map_one];exact .one ..
  | cons u l ih =>
    rw [List.prod_cons,map_mul,List.length_cons,Nat.succ_mul,add_comm]
    exact (p u (w u List.mem_cons_self)).mul (ih fun v h => w v (List.mem_cons_of_mem _ h))

end WilliamsSSE.Paper.Routes
