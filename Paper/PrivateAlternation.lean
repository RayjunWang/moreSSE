import Paper.PrivateRealize

/-! # The two lists on each side give the required alternating network -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Subdivision
open Williams Williams.Restriction Williams.Restriction.Windows Williams.Restriction.Chains
open scoped Classical

variable {V E : Type} {n K d i j : ℕ}

variable {G : Weighted V E} {p : E → Prop} {A : Names G n} {D U F W : List ℕ}

theorem alternates (a : Parts G p K A.left D U) (b : Parts G p K A.right F W) :
    Network.Alternates (A.graph p) D U F W where
  nodup := by
    refine List.nodup_append'.mpr ⟨a.nodup,b.nodup,?_⟩
    intro k u v
    obtain ⟨x,_,e⟩ := (a.all _).mp u
    obtain ⟨y,_,f⟩ := (b.all _).mp v
    exact A.apart x y (e.trans f.symm)
  left := by
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := (a.all _).mp hi
    obtain ⟨y,_,rfl⟩ := (a.all _).mp hj
    exact A.left_left p x y
  right := by
    intro i hi j hj
    obtain ⟨x,_,rfl⟩ := (b.all _).mp hi
    obtain ⟨y,_,rfl⟩ := (b.all _).mp hj
    exact A.right_right p x y
  out := by
    intro i hi j hj k h
    obtain ⟨x,_,rfl⟩ := (a.all _).mp hi
    obtain ⟨y,_,rfl⟩ := (b.all _).mp hj
    rw [A.out] at h
    split at h
    · exact List.mem_singleton.mp h
    exact (List.not_mem_nil h).elim
  back := by
    intro i hi j hj k h
    obtain ⟨x,_,rfl⟩ := (b.all _).mp hi
    obtain ⟨y,_,rfl⟩ := (a.all _).mp hj
    rw [A.back] at h
    split at h
    · exact List.mem_singleton.mp h
    exact (List.not_mem_nil h).elim

end WilliamsSSE.Paper.Subdivision
end
