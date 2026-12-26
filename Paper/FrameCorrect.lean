import Paper.FrameSigns

/-! # Correcting every intermediate sign while preserving the exact product -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Frames
open Growth
variable {G S : Type} [Group G] [AddCommGroup S]
  {σ : G → S} {l r : List G} {x y : G} {a b : S} {k : ℕ}

def Brief (l : List G) (k : ℕ) (x : G) :=
  ∃ r : List G, List.Sublist r l ∧ r.length ≤ k ∧ r.prod = x

def Adjusted (l : List G) (k : ℕ) (y : G) :=
  ∃ u v x, Brief l k u ∧ Brief l k v ∧ x ∈ l ∧ u*x*v⁻¹=y

omit [Group G] in
theorem member (h : x ∈ l) (σ : G → S) : σ x ∈ values σ l :=
  included (List.mem_map.mpr ⟨x,h,rfl⟩)

theorem sublist_sign (s : Signs σ) (u : List.Sublist r l) : σ r.prod ∈ values σ l := by
  induction r with
  | nil => rw [List.prod_nil,s.one]; exact (values σ l).zero_mem
  | cons x r ih =>
    rw [List.prod_cons,s.mul]
    exact (values σ l).add_mem (member (u.subset List.mem_cons_self) _)
      (ih ((List.sublist_cons_of_sublist x (List.Sublist.refl r)).trans u))

theorem Brief.sign (s : Signs σ) (u : Brief l k x) : σ x ∈ values σ l := by
  obtain ⟨r,p,_,rfl⟩ := u
  exact sublist_sign s p

variable [Finite S]

theorem normalize (s : Signs σ) (w : Nat.card S ≤ 2^k)
    (h : r ⊆ l) (p : Brief l k x) (q : σ (x*r.prod)+a=0) :
    ∃ (t : List G) (y : G), t.length = r.length ∧
      (∀ z ∈ t, σ z=0 ∧ Adjusted l k z) ∧ Brief l k y ∧ σ y+a=0 ∧ t.prod*y=x*r.prod := by
  induction r generalizing x with
  | nil =>
    refine ⟨[],x,rfl,by simp,p,?_,by simp⟩
    simpa using q
  | cons v r ih =>
    have hv : v ∈ l := h List.mem_cons_self
    have u : σ (x*v) ∈ values σ l := by
      rw [s.mul]
      exact (values σ l).add_mem (p.sign s) (member hv _)
    obtain ⟨d,f,b,e⟩ := small_repr s w u
    have m : Brief l k d.prod := ⟨d,f,b,rfl⟩
    have j : σ (d.prod*r.prod)+a=0 := by
      rw [List.prod_cons,← mul_assoc,s.mul] at q
      rw [s.mul,e,q]
    obtain ⟨t,y,len,tg,bg,sy,one⟩ := ih (fun _ z => h (List.mem_cons_of_mem _ z)) m j
    refine ⟨x*v*d.prod⁻¹ :: t,y,by simp [len],?_,bg,sy,?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact ⟨by rw [s.mul,s.inv,e,s.double],x,d.prod,v,p,m,hv,rfl⟩
      exact tg z hz
    · rw [List.prod_cons,mul_assoc,one,← mul_assoc,inv_mul_cancel_right,List.prod_cons,mul_assoc]

theorem correct (s : Signs σ) (w : Nat.card S ≤ 2^k) (q : σ l.prod+a=0) :
    ∃ (t : List G) (y : G), t.length = l.length ∧
      (∀ z ∈ t, σ z=0 ∧ Adjusted l k z) ∧ Brief l k y ∧ σ y+a=0 ∧ t.prod*y=l.prod := by
  have p : Brief l k 1 := ⟨[],List.nil_sublist _,Nat.zero_le _,rfl⟩
  simpa only [one_mul] using normalize s w (List.Subset.refl l) p
    (a:=a) (by rwa [one_mul])

theorem phases {J : Type} [Fintype J] {f : G → J → ZMod 2} {v : J → ZMod 2}
    (mul : ∀ x y, f (x*y) = f x + f y) (q : f l.prod+v=0) :
    ∃ (t : List G) (y : G), t.length = l.length ∧
      (∀ z ∈ t, f z=0 ∧ Adjusted l (Fintype.card J) z) ∧
      Brief l (Fintype.card J) y ∧ f y+v=0 ∧ t.prod*y=l.prod := by
  classical
  have s : Signs f := by
    refine ⟨mul,fun a => funext fun i => ?_⟩
    change a i + a i = 0
    rw [← two_mul,show (2 : ZMod 2) = 0 from rfl,zero_mul]
  exact correct s (by simp [Nat.card_eq_fintype_card,ZMod.card]) q

end WilliamsSSE.Paper.Frames
