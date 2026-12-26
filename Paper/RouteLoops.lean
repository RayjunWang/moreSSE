import Paper.RouteReach

/-! # Computing a generating list by cancellation in a labelled graph -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Routes
variable {V M : Type} {x y z : V} {a b c d : M} {n : ℕ}
variable {g : List (Link V M)} {e : Link V M}
variable [Monoid M]

def Link.flip (e : Link V M) : Link V M := ⟨e.dst,e.src,e.back,e.go⟩

structure TwoWay (g : List (Link V M)) : Prop where
  rev : ∀ e ∈ g, e.flip ∈ g
  inv : ∀ e ∈ g, e.go*e.back = 1

theorem Trail.flip (l : TwoWay g) (h : Trail g x y a b) : Trail g y x b a := by
  induction h with
  | idle => exact .idle _
  | atom t => exact .atom (l.rev _ t)
  | join _ _ i j => exact j.join i

theorem Trail.cancel (l : TwoWay g) (h : Trail g x y a b) : a*b=1 := by
  induction h with
  | idle => exact one_mul _
  | atom t => exact l.inv _ t
  | @join _ _ _ _ _ c d _ _ i j => rw [mul_assoc,← mul_assoc c d,j,one_mul,i]

def loops (g : List (Link V M)) (x : V) : Submonoid M where
  carrier := {a | ∃ b, Trail g x x a b}
  one_mem' := ⟨1,.idle _⟩
  mul_mem' := by
    rintro a b ⟨c,i⟩ ⟨d,j⟩
    exact ⟨_,i.join j⟩

variable [DecidableEq V]

def close (g : List (Link V M)) (x : V) (e : Link V M) : Option M :=
  (route g x e.src).bind fun p => (route g x e.dst).map fun q => p.1 * e.go * q.2

def generators (g : List (Link V M)) (x : V) : List M := g.filterMap (close g x)

def generated (g : List (Link V M)) (x : V) : Submonoid M :=
  Submonoid.closure {m | m ∈ generators g x}

theorem contained (l : TwoWay g) (x : V) : generated g x ≤ loops g x := by
  apply Submonoid.closure_le.mpr
  intro a u
  obtain ⟨e,h,i⟩ := List.mem_filterMap.mp u
  obtain ⟨p,r,s⟩ := Option.bind_eq_some_iff.mp i
  obtain ⟨q,t,rfl⟩ := Option.map_eq_some_iff.mp s
  exact ⟨_,((sound r).join (.atom h)).join ((sound t).flip l)⟩

theorem add (h : e ∈ g) {p q : M × M} (r : route g x e.src = some p)
    (s : route g x e.dst = some q) : p.1 * e.go * q.2 ∈ generated g x := by
  apply Submonoid.subset_closure
  exact List.mem_filterMap.mpr ⟨e,h,by simp [close,r,s]⟩

theorem insert (l : TwoWay g) (h : Trail g y z a b) {p q : M × M}
    (r : route g x y = some p) (s : route g x z = some q) :
    p.1 * a * q.2 ∈ generated g x := by
  induction h generalizing p q with
  | idle =>
    obtain rfl := Option.some.inj (r.symm.trans s)
    rw [mul_one,(sound r).cancel l]
    exact (generated g x).one_mem
  | atom h => exact add h r s
  | join i _ u v =>
    obtain ⟨t,w⟩ := complete ((sound r).join i)
    have h := (generated g x).mul_mem (u r w) (v w s)
    simpa only [mul_assoc,← mul_assoc t.2 t.1,((sound w).flip l).cancel l,one_mul] using h

theorem span (l : TwoWay g) (x : V) : generated g x = loops g x := by
  refine le_antisymm (contained l x) ?_
  rintro a ⟨b,h⟩
  simpa using insert l h (start g x) (start g x)

end WilliamsSSE.Paper.Routes
