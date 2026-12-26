import Paper.ImageLetterSize

/-! # Counting all the fields in a signed path -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.ImageBasis
open Matrix Module WilliamsSSE.Lattice WilliamsSSE.Paper.Prescription
open WilliamsSSE.Paper.Pivot (Z Small)
variable {m n k a b r t d l : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    {M : Matrix (Fin m) J ℤ} {C : Z m k}

open Fast Fast.Route
open WilliamsSSE.Signed (Chain)
open ShortLag (digits)
open Machine.Binary
open Finset
variable {F : Z m m} {G : Z n n} {X : Z m n} {w : List Letter}

def string (s : List Letter) :=
  Nat.pair (2^s.length) (encode (fun i => (s.get i).code) 0)

theorem string_injective : Function.Injective string := by
  intro s t e
  obtain ⟨u,v⟩ := Route.unpair_eq e
  have a := Route.unary_eq u
  have l : s.length = t.length := a
  apply List.ext_get l
  intro i b c
  apply Letter.injective
  have eq := congrArg (fun z => head (drop z i)) v
  exact (head_encode (fun j => (s.get j).code) 0 ⟨i,b⟩).symm.trans
    (eq.trans (head_encode (fun j => (t.get j).code) 0 ⟨i,c⟩))

def charges (l d b : ℕ) := 2 * (l+1 + (432 * (l * oneSize d b) + 1))

theorem string_size (t : ∀ s ∈ w, s.size ≤ oneSize d b) :
    digits (string w) ≤ charges w.length d b := by
  have a : (∑ i, (w.get i).size) ≤ w.length * oneSize d b := by
    have e := sum_le_sum (s:=univ) (fun i _ => t (w.get i) (List.get_mem w i))
    simpa using e
  have c := stream_bound w.get
  unfold string charges
  apply (digits_pair ..).trans
  rw [digits_unary]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (c.trans (by gcongr)) _)

theorem charges_poly (P : Polynomial ℕ) :
    ∃ Q : Polynomial ℕ, ∀ z, charges (2*z) z (P.eval z) ≤ Q.eval z := by
  have t := Fast.Tiny.index (n:=id (α:=ℕ))
  have u : Fast.Tiny id (fun x => P.eval x) := ⟨P,fun _ => le_rfl⟩
  have e : Fast.Tiny id (fun z => charges (2*z) z (P.eval z)) := by
    unfold charges oneSize
    repeat' first | exact t | exact u | apply Fast.Tiny.const | apply Fast.Tiny.add | apply Fast.Tiny.mul
  exact e

end WilliamsSSE.Paper.ImageBasis
end
