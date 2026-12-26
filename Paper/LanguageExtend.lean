import Paper.LanguageRight

/-! # Extension of every finite walk to the right -/
set_option autoImplicit false
section
namespace WilliamsSSE.Paper.Words.Language
open Matrix Finset Filter
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ} {i j : I}
  {n : ℕ}

def Essential (A : Matrix I I ℕ) : Prop :=
  ∀ i, (∃ j, A i j ≠ 0) ∧ ∃ j, A j i ≠ 0

omit [Fintype I] [DecidableEq I] in
theorem ray_from (p : Essential A) (i : I) : ∃ w : ℕ → Letter A, Ray w ∧ (w 0).1 = i := by
  choose b h using (fun j => (p j).1)
  let v : ℕ → I := Nat.rec (motive:=fun _ => I) i (fun _ j => b j)
  let w : ℕ → Letter A := fun k => ⟨v k,b (v k),⟨0,Nat.pos_of_ne_zero (h (v k))⟩⟩
  exact ⟨w,fun _ => rfl,rfl⟩

theorem to_ray (p : Essential A) {s : List (Letter A)} (e : s ∈ atVertex A n i) :
    ∃ w : ℕ → Letter A, Ray w ∧ (w 0).1 = i ∧ prefixOf n w = s := by
  induction n generalizing i s with
  | zero =>
    have b : s = [] := by simpa [atVertex] using e
    obtain ⟨w,h,u⟩ := ray_from p i
    exact ⟨w,h,u,b.symm⟩
  | succ n ih =>
    obtain ⟨b,d,v,rfl⟩ := atVertex_succ.mp e
    obtain ⟨w,h,t,rfl⟩ := ih v
    exact ⟨_,h.prepend ⟨_,b⟩ t.symm,rfl,rfl⟩

end WilliamsSSE.Paper.Words.Language
end
