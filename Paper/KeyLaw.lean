import Paper.Identification

/-!
# Uniform parsing and the two independent walks

The product identity applies to arbitrary rational tests of the final
states and entire lists of factors, with all initial fields fixed.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit.Encoding
open Rates Binding Codec Protocol Game
open scoped Classical

open Enrollment

theorem uniform_seed (p : Params) (T : Enrollment.Seed p → ℚ) :
    avg (fun x => T ((Codec.seed p).symm x)) =
      avg (fun u => avg (fun v => avg (fun e =>
        avg (fun c => avg (fun d => T (u,v,e,c,d)))))) := by
  rw [avg_equiv (Codec.seed p).symm _ T (fun _ => rfl)]
  simp only [avg_pair]

theorem independent (p : Params) (u v : VectorFields p) (e : ErrorFields p)
    (F G : State p.d × List (Pair p.d) → ℚ) :
    avg (fun t : Moves p × Moves p =>
      F (leftRun p (u,v,e,t.1,t.2)) * G (rightRun p (u,v,e,t.1,t.2))) =
      avg (fun c => F (leftRun p (u,v,e,c,c))) *
      avg (fun d => G (rightRun p (u,v,e,d,d))) := by
  let f := fun c => F (leftRun p (u,v,e,c,c))
  let g := fun d => G (rightRun p (u,v,e,d,d))
  change avg (fun t : Moves p × Moves p => f t.1 * g t.2) = avg f * avg g
  rw [avg_pair, mul_comm, ← avg_mul]
  exact avg_congr fun c => (avg_mul (f c) g).trans (mul_comm _ _)

theorem independent_fields (p : Params) (u v : VectorFields p) (e : ErrorFields p)
    (F G : State p.d × List (Pair p.d) → ℚ) :
    avg (fun x : Vec (p.lam*p.g) × Vec (p.lam*p.g) =>
      let c := (fields p.lam (field p.g)).symm x.1
      let d := (fields p.lam (field p.g)).symm x.2
      F (leftRun p (u,v,e,c,d)) * G (rightRun p (u,v,e,c,d))) =
      avg (fun c => F (leftRun p (u,v,e,c,c))) *
      avg (fun d => G (rightRun p (u,v,e,d,d))) := by
  rw [← independent]
  let a := (fields p.lam (field p.g)).symm
  exact avg_equiv (a.prodCongr a) _ _ (fun _ => rfl)

end SSEID.Circuit.Encoding
end
