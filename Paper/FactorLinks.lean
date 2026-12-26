import Paper.FactorList

/-!
# Agreement of every link with the word checker, in both directions
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Binding Codec Protocol Game
open WilliamsSSE (Square ValidWord rectangle decode)
open WilliamsSSE.Checks (flatten rectangle_flatten)
open scoped Classical
variable {d h b : ℕ} {A B : Mat d} {z : Factors d h}

theorem links (A B : Mat d) (z : Factors d h) :
    ValidWord (vertex A) (vertex B) (factorList z) ↔
      joint (z 0) false = A ∧
      (∀ i : Fin h, joint (z i.castSucc) true = joint (z i.succ) false) ∧
      joint (z (Fin.last h)) true = B := by
  induction h generalizing A with
  | zero =>
    rw [factorList,List.ofFn_succ,List.ofFn_zero,first_letter]
    change (_ ∧ vertex _ = vertex B) ↔ _
    rw [vertex_inj]
    exact and_congr_right fun _ => ⟨fun e => ⟨fun i => i.elim0,e⟩,And.right⟩
  | succ h ih =>
    let t : Factors d h := fun i => z i.succ
    rw [factorList,List.ofFn_succ,first_letter]
    change (_ ∧ ValidWord (vertex _) (vertex B) (factorList t)) ↔ _
    rw [ih]
    refine and_congr_right fun _ => ⟨?_,?_⟩
    · rintro ⟨e,g,f⟩
      refine ⟨?_,f⟩
      intro i
      refine Fin.cases e.symm (fun j => ?_) i
      exact g j
    rintro ⟨g,f⟩
    exact ⟨(g 0).symm,fun i => g i.succ,f⟩

theorem chain_iff (z : Factors d h) (A B : Mat d) (b : ℕ) :
    Chain b A B z ↔ (∀ m s i j, z m s i j < 2^b) ∧
      ValidWord (vertex A) (vertex B) (factorList z) := by
  rw [links,Chain]
  simp only [joint_eq,funext_iff]

end SSEID.Circuit.Encoding
end
