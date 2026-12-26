import Paper.PrivateAll

/-! # The incidence product counts the named one-step extensions -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p : E → Prop} {A : Names G n}
  {D U F W : List ℕ} {R : Type} [CommRing R] [Fintype V] [Fintype E]

def joins (G : Weighted V E) (p : E → Prop) {n : ℕ} (x y : G.Trace n) :
    Finset (G.Trace (n+1)) :=
  Finset.univ.filter fun z => G.Legal p z ∧ G.front z = x ∧ G.rear z = y

theorem Parts.asSet {c : G.Trace n ↪ ℕ} (a : Parts G p K c D U) :
    (D ++ U).toFinset = paths G p c := by
  ext i
  rw [List.mem_toFinset,a.all,mem_paths]

theorem count_joins (b : Parts G p K A.right F W) (x y : G.Trace n) :
    dot (F ++ W) (fun k => ((A.graph p).count (A.left x) k : R))
      (fun k => ((A.graph p).count k (A.left y) : R)) =
      ((joins G p x y).card : R) := by
  rw [dot,← List.sum_toFinset _ b.nodup,b.asSet,paths,Finset.sum_map]
  let J := Finset.univ.filter (fun z : G.Trace (n+1) => G.Legal p z)
  trans ∑ z ∈ J, if G.front z = x ∧ G.rear z = y then (1 : R) else 0
  · refine Finset.sum_congr rfl ?_
    intro z hz
    have v := (Finset.mem_filter.mp hz).2
    rw [Network.count,Network.count,A.out,A.back]
    by_cases u : G.front z = x <;> by_cases w : G.rear z = y <;> simp [u,w,v]
  trans ∑ _z ∈ J.filter (fun z => G.front z = x ∧ G.rear z = y), (1:R)
  · conv_rhs => rw [Finset.sum_filter]
    all_goals
      apply Finset.sum_congr rfl
      intro z _
      split_ifs <;> rfl
  rw [Finset.sum_const,nsmul_eq_mul,mul_one]
  have e : J.filter (fun z => G.front z = x ∧ G.rear z = y) = joins G p x y := by
    ext z
    simp [J,joins]
  rw [e]

theorem forward (a : Parts G p K A.left D U) (b : Parts G p K A.right F W)
    {x y : G.Trace n} (hx : G.Legal p x) (hy : G.Legal p y) (t : R) :
    jump ((A.graph p).matrix t) (F ++ W) (A.left x) (A.left y) =
      -(t * (joins G p x y).card) := by
  have r := alternates a b
  have m := (a.all _).mpr ⟨x,hx,rfl⟩
  have l := (a.all _).mpr ⟨y,hy,rfl⟩
  rw [Network.jump_two t (show 0+1=1 by decide) r.out r.back _ m _ l,Network.two,
    count_joins b x y]

end WilliamsSSE.Paper.Subdivision
end
