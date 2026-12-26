import Paper.LocalOrder
import Paper.FormsSolver

/-! # An executable test for all allowed directed edges -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Local
open Matrix Forms WilliamsSSE.Paper.Routes
variable {s n N H K g d δ : ℕ} {w : Option (Fin s) → ℤ}
  {X Y Z : Tuple (Option (Fin s)) n} {P Q : Mat n}

abbrev Step (s n : ℕ) := Link (Tuple (Option (Fin s)) n) (Mat n)

def test (w : Option (Fin s) → ℤ) (δ : ℕ) (e : Labeled s n) : Bool :=
  decide (0 < δ ∧ e.go * e.back = (δ:ℤ) • 1 ∧ e.back * e.go = (δ:ℤ) • 1 ∧
    (∀ i, e.src i * e.go = e.go * e.dst i) ∧
    ∀ i j, (δ:ℤ) ∣ (e.back * value w e.src) i j)

def step (δ : ℕ) (e : Labeled s n) : Step s n :=
  ⟨e.src,e.dst,rational n e.go,divide δ e.back⟩

def directs (w : Option (Fin s) → ℤ) (d n N : ℕ) : List (Step s n) :=
  [1,d].flatMap fun δ => ((raw s n N).filter (test w δ)).map (step δ)

theorem test_iff {e : Labeled s n} :
    ((δ ∈ [1,d]) ∧ e ∈ raw s n N ∧ test w δ e = true) ↔
    Direct w d N δ e.src e.dst e.go e.back := by
  rw [test,decide_eq_true_eq,raw_mem]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  exact ⟨fun ⟨q,⟨a,b,c,u⟩,p,l,r,v,g⟩ => ⟨p,q,a,b,c,u,l,r,v,divides.mpr g⟩,
    fun ⟨p,q,a,b,c,u,l,r,v,g⟩ => ⟨q,⟨a,b,c,u⟩,p,l,r,v,divides.mp g⟩⟩

theorem directs_mem {e : Step s n} : e ∈ directs w d n N ↔
    Directs w d N e.src e.dst e.go e.back := by
  simp only [directs,List.mem_flatMap,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨δ,h,a,⟨t,f⟩,rfl⟩
    exact ⟨δ,a.go,a.back,test_iff.mp ⟨h,t,f⟩,rfl,rfl⟩
  · obtain ⟨X,Y,P,Q⟩ := e
    rintro ⟨δ,A,B,h,t,u⟩
    change rational n A = P at t
    change divide δ B = Q at u
    obtain ⟨p,r,f⟩ := (test_iff (e:=⟨X,Y,A,B⟩)).mpr h
    exact ⟨δ,p,_,⟨r,f⟩,by rw [← t,← u]; rfl⟩

end WilliamsSSE.Paper.Local
