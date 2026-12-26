import Paper.CollectRelations

/-! # Finite stages enumerating formal derivations of word equality -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

def request (n : ℕ) : Request :=
  (Encodable.decode (α := Request) n).getD ([], (0,0,nilTerms), (0,0,nilTerms))

def combine (x y : Claim) : List Claim :=
  [(x.2,x.1), (x.1 ++ y.1, x.2 ++ y.2), guard (x.2 = y.1) x.1 y.2]

def advance (N n : ℕ) (l : List Claim) : List Claim :=
  l ++ initial N (request n) ++ l.flatMap fun x => l.flatMap (combine x)

def stage (N : ℕ) : ℕ → List Claim
  | 0 => []
  | n+1 => advance N n (stage N n)

def Derived (N : ℕ) (u v : Script) := ∃ n, (u,v) ∈ stage N n

variable {N n m : ℕ} {u v x y : Script} {c : Claim}

theorem stage_mono (s : n ≤ m) (h : c ∈ stage N n) : c ∈ stage N m := by
  induction s with
  | refl => exact h
  | step _ ih =>
    rw [stage,advance]
    exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem true_combine {a b : Claim} (f : trueClaim N a) (g : trueClaim N b) :
    ∀ d ∈ combine a b, trueClaim N d := by
  intro d e
  simp only [combine,List.mem_cons,List.not_mem_nil,or_false] at e
  rcases e with rfl|rfl|rfl
  · exact Eq.symm f
  · change run N (a.1 ++ b.1) = run N (a.2 ++ b.2)
    unfold trueClaim at f g
    rw [run_append,run_append,f,g]
  apply true_guard
  intro h
  exact Eq.trans f ((congrArg (run N) h).trans g)

theorem true_stage (N n : ℕ) : ∀ d ∈ stage N n, trueClaim N d := by
  induction n with
  | zero => simp [stage]
  | succ t ih =>
    intro d e
    rw [stage,advance] at e
    rcases List.mem_append.mp e with q|q
    · rcases List.mem_append.mp q with a|a
      · exact ih d a
      exact true_inputs _ _ _ _ _ _ _ _ d a
    obtain ⟨a,h,b⟩ := List.mem_flatMap.mp q
    obtain ⟨z,k,m⟩ := List.mem_flatMap.mp b
    exact true_combine (ih a h) (ih z k) d m

theorem Derived.sound (h : Derived N u v) : run N u = run N v := by
  obtain ⟨n,e⟩ := h
  exact true_stage _ _ _ e

theorem from_inputs (w : Script) (i j k l : ℕ) (a b : Terms)
    (h : (u,v) ∈ inputs N w i j k l a b) : Derived N u v := by
  let z : Request := (w,(i,j,a),(k,l,b))
  let n := Encodable.encode z
  have e : request n = z := by simp only [request,n,Encodable.encodek,Option.getD_some]
  refine ⟨n+1,?_⟩
  rw [stage,advance,e]
  exact List.mem_append_left _ (List.mem_append_right _ h)

theorem from_combine (p : Derived N u v) (q : Derived N x y)
    (a : c ∈ combine (u,v) (x,y)) : Derived N c.1 c.2 := by
  obtain ⟨n,t⟩ := p
  obtain ⟨m,r⟩ := q
  refine ⟨max n m + 1,?_⟩
  rw [stage,advance]
  apply List.mem_append_right
  exact List.mem_flatMap.mpr ⟨_,stage_mono (le_max_left n m) t,
    List.mem_flatMap.mpr ⟨_,stage_mono (le_max_right n m) r,a⟩⟩

end WilliamsSSE.Paper.CentralWord
end
