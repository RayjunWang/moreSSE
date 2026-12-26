import Paper.CollectCentral
import Paper.CollectRepresent
import Paper.CollectSearch

/-! # The search terminates exactly as required for each input -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

open scoped Classical

abbrev Problem := ℕ × Script

def guess (q : ℕ) :=
  (Encodable.decode (α := List ℕ × ℕ) q).getD ([],0)

def good (p : Problem) := 0 < p.1 ∧ central p.1 p.2

def evidence (p : Problem) (q : ℕ) :=
  (relative p.2, representative p.1 (guess q).1) ∈ stage p.1 (guess q).2

/-- Invalid inputs accept the first stopping index and then return none. -/
def ready (p : Problem) (q : ℕ) := ¬good p ∨ evidence p q

theorem good_iff (N : ℕ) (w : Script) :
    good (N,w) ↔ 0 < N ∧ project (run N w) = 1 :=
  and_congr_right fun _ => central_iff N w

theorem halts (p : Problem) : ∃ q, ready p q := by
  obtain ⟨N,w⟩ := p
  by_cases g : good (N,w)
  · obtain ⟨h,e⟩ := (good_iff N w).mp g
    let z : Layers.relativeGroup N h := ⟨run N (relative w), valid_relative h e⟩
    obtain ⟨v,eq,_⟩ := Cycles.normal_form h z
    have u : run N (relative w) = run N (representative N (digits v)) := by
      rw [rep_value h, vector_digits,eq]
    obtain ⟨m,hm⟩ := (derives_iff N _ _).mpr u
    refine ⟨Encodable.encode (digits v,m), Or.inr ?_⟩
    simpa only [evidence,guess,Encodable.encodek,Option.getD_some] using hm
  exact ⟨0,Or.inl g⟩

def index (p : Problem) : ℕ := Nat.find (halts p)

def answer (p : Problem) (q : ℕ) : Option (List ℕ) :=
  if good p then some (normalize p.1 (guess q).1) else none

def solver (p : Problem) : Option (List ℕ) := answer p (index p)

theorem selected {N : ℕ} {w : Script} (h : 0 < N) (e : project (run N w) = 1) :
    let v := vector N (guess (index (N,w))).1
    solver (N,w) = some (digits v) ∧
      (Layers.encode h (Cycles.weighted v)).val = strip (aug h) (run N w) := by
  have hp := (good_iff N w).mpr ⟨h,e⟩
  have s : ready (N,w) (index (N,w)) := Nat.find_spec (halts _)
  have m := s.resolve_left (not_not.mpr hp)
  have u := true_stage _ _ _ m
  change run N (relative w) = run N (representative N (guess (index (N,w))).1) at u
  rw [run_relative h,rep_value h] at u
  refine ⟨?_,u.symm⟩
  simp only [solver,answer,if_pos hp,digits_vector]

end WilliamsSSE.Paper.CentralWord
end
