import Paper.SchurSlide

/-! # Passing one block through the other -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.SchurLift
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R : Type} [CommRing R] {i j p q k N : ℕ} {l t : List ℕ}
open Scan Layers
variable {M B : Table (RingAt N)} {h : 0 < N}

def bill (h : 0 < N) (l : List ℕ) : List ℕ → Table (RingAt N) → SG.Vector N
  | [], _ => 0
  | q::t, M => amount h q l M + bill h l t (eliminate M q)

def Regular (h : 0 < N) (l : List ℕ) : List ℕ → Table (RingAt N) → Prop
  | [], _ => True
  | q::t, M => Ready h q l M ∧ Regular h l t (eliminate M q)

theorem block (g : Regular h l t M) (nd : (t++l).Nodup) (kn : k ∉ t++l) :
    lift k (t++l) M=price h (bill h l t M)*lift k (l++t) M := by
  induction t generalizing M with
  | nil => rw [bill,price_zero,one_mul,List.append_nil];rfl
  | cons q t ih =>
    rw [Regular] at g
    rw [List.cons_append,List.nodup_cons] at nd
    rw [List.cons_append,List.mem_cons,not_or] at kn
    have z := prepend (List.perm_append_comm (l₁:=t) (l₂:=l)) nd.1 (ih g.2 nd.2 kn.2)
    have u : (q::(l++t)).Nodup := by
      rw [List.nodup_cons,List.mem_append,or_comm,← List.mem_append]
      exact ⟨nd.1,List.perm_append_comm.nodup_iff.mpr nd.2⟩
    have w : k ∉ q::(l++t) := by
      rw [List.mem_cons,not_or,List.mem_append,or_comm,← List.mem_append]
      exact kn
    rw [List.cons_append,z,slide g.1 u w,bill,add_comm,price_add,mul_assoc]

end WilliamsSSE.Paper.SchurLift
end
