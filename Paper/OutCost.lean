import Paper.SignalCost
import Paper.ColumnLayout

/-! # Compiling products and unequal strips to ordinary binary wires -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}

variable {U : Code Y} {V : Code Z} {F : X → Y} {G : X → Z}

theorem Out.identity (S : Code X) : Out S 0 S id := by
  intro v h
  exact Builds.given (Set.singleton_subset_iff.mpr h)

theorem Out.bound (p : Out S a U F) (h : a ≤ b) : Out S b U F :=
  fun w l => (p w l).bound h

theorem Out.pair (p : Out S a U F) (q : Out S a V G) :
    Out S a (duo U V) (fun x => (F x,G x)) := by
  rintro _ (⟨v,hv,rfl⟩|⟨v,hv,rfl⟩)
  · exact p v hv
  exact q v hv

theorem Out.left {H : X → Y × Z} (p : Out S a (duo U V) H) :
    Out S a U (fun x => (H x).1) :=
  fun v l => p _ (.inl ⟨v,l,rfl⟩)

theorem Out.right {H : X → Y × Z} (p : Out S a (duo U V) H) :
    Out S a V (fun x => (H x).2) :=
  fun v l => p _ (.inr ⟨v,l,rfl⟩)

theorem Out.parallel {P : X → J → Y} (q : ∀ j, Out S a U (fun x => P x j)) :
    Out S a (tab J U) P := by
  intro v h
  obtain ⟨j,w,k,rfl⟩ := Set.mem_iUnion.mp h
  exact q j w k

theorem Out.atIdx {P : X → J → Y} (p : Out S a (tab J U) P) (j : J) :
    Out S a U (fun x => P x j) :=
  fun v h => p _ (Set.mem_iUnion.mpr ⟨j,v,h,rfl⟩)

theorem Out.columns {l : J → ℕ} {P : X → Ragged l} (q : ∀ j, Bus S a (fun x => P x j)) :
    Out S a (gridCode l) P := by
  intro v h
  obtain ⟨j,w,k,rfl⟩ := Set.mem_iUnion.mp h
  exact (q j).out w k

theorem Out.column {l : J → ℕ} {P : X → Ragged l} (p : Out S a (gridCode l) P) (j : J) :
    Bus S a (fun x => P x j) :=
  fun i => p _ (Set.mem_iUnion.mpr ⟨j,_,⟨i,rfl⟩,rfl⟩)

theorem Out.encode {e : Y ≃ Vec n} (l : Layout U e) (p : Out S a U F) :
    Bus S a (fun x => e (F x)) := fun j => p _ (l.1 j)

theorem decode_cost {e : Y ≃ Vec n} (l : Layout U e) :
    Out (coord n) 0 U e.symm := by
  intro w hw
  rcases l.reverse (show w ∘ e.symm ∈ read e.symm U from ⟨w,hw,rfl⟩) with a|⟨b,h⟩
  · exact Builds.given (Set.singleton_subset_iff.mpr a)
  rw [← h]
  exact Builds.const b

theorem Out.bundle {e : Y ≃ Vec n} (l : Layout U e) (p : Out S a U F) :
    Builds S (read F U) (n*a) := by
  have q := (p.encode l).bundle
  have r : Builds (read (fun x => e (F x)) (coord n)) (read F U) 0 := by
    refine ⟨_,_,.start,le_rfl,?_⟩
    rintro _ ⟨v,h,rfl⟩
    rcases l.2 v h with ⟨b,rfl⟩|⟨i,rfl⟩
    · exact .inr ⟨b,rfl⟩
    exact .inl ⟨_,⟨i,rfl⟩,rfl⟩
  exact q.seq r

theorem Bus.update {g : X → Vec n} {v : X → B} (i : Fin n)
    (h : Bus S c g) (u : Signal S c v) : Bus S c (fun x => Function.update (g x) i (v x)) := by
  intro j
  by_cases t : j = i
  · subst j; simp only [Function.update_self]; exact u
  simp only [Function.update_of_ne t]
  exact h j

end SSEID.Hill
end
