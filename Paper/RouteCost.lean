import Paper.RouteLength

/-! # Word length in the quotient graph under a map from an arbitrary group -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Routes
variable {V M : Type} {x y z : V} {a b c d : M} {n : ℕ}
variable {g : List (Link V M)} {e : Link V M}

variable [Monoid M] {m k : ℕ} {G C : Type} [Group G] [Group C]
  {π : G →* M} {σ : G →* C} {u v : G}

def Cost (g : List (Link V M)) (x : V) (n : ℕ) (a : M) :=
  ∃ b m, m ≤ n ∧ Walk g m x x a b

theorem Cost.mono (q : Cost g x m a) (p : m ≤ n) : Cost g x n a := by
  obtain ⟨b,k,w,t⟩ := q
  exact ⟨b,k,w.trans p,t⟩

theorem Cost.one (g : List (Link V M)) (x : V) (n : ℕ) : Cost g x n 1 :=
  ⟨1,0,Nat.zero_le _,.idle _⟩

theorem Cost.mul (p : Cost g x m a) (q : Cost g x n b) : Cost g x (m+n) (a*b) := by
  obtain ⟨c,i,w,s⟩ := p
  obtain ⟨d,j,h,t⟩ := q
  exact ⟨d*c,i+j,Nat.add_le_add w h,s.join t⟩

def shift (g : List (Link V M)) (x : V) (k : ℕ) (π : G →* M) (σ : G →* C) (a b : C) :=
  ∃ u, Cost g x k (π u) ∧ a * σ u = b

theorem lift_walk {z : C} (h : Search.Path (shift g x k π σ) n 1 z) :
    ∃ u, Cost g x (n*k) (π u) ∧ σ u = z := by
  induction n generalizing z with
  | zero =>
    rw [Search.zero] at h
    exact ⟨1,by rw [map_one];exact .one ..,(map_one σ).trans h⟩
  | succ n ih =>
    obtain ⟨a,r,t⟩ := Search.Path.split (m:=n) (n:=1) h
    obtain ⟨v,c,rfl⟩ := ih r
    rw [Nat.succ_mul]
    rcases Search.one.mp t with rfl | ⟨u,w,rfl⟩
    · exact ⟨v,c.mono (Nat.le_add_right ..),rfl⟩
    exact ⟨v*u,by rw [map_mul];exact c.mul w,map_mul ..⟩

end WilliamsSSE.Paper.Routes
