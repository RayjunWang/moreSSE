import Paper.GenerationCost

/-! # In a conditioned query only the one-way image is a free input -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}

theorem Out.constant (q : Code Y) (y : Y) : Out S c q (fun _ => y) := by
  intro w _
  exact (Builds.const (w y)).bound (Nat.zero_le _)

variable (f : Vec n → Vec n)
def plugCost (n : ℕ) := formCost (rowLen n) 0 0

theorem inject_cost (z : Tape f) (i : Stage n) (j : Ix n)
    (h : Vec i.val) (r : Vec n) (c : B) :
    Out (coord n) (plugCost n) (publicCode f) (fun y => injectBit f z i j y h r c) := by
  have u := (Bus.input n).alter (u:=f ∘ z.1) j
  have v := (Bus.fixed (coord n) (c:=0) z.2.1.1.2.1).toe (k:=initialWidth f)
    (u.encode (row_layout n))
  exact (Out.constant _ _).pair (v.out.pair (Out.constant _ _))

def testCost (n c : ℕ) := budgetLen n * plugCost n + c

theorem query_cost (t : Public f → Bool) (h : Builds (publicCode f) (single t) c)
    (z : Tape f) (i : Stage n) (j : Ix n) (v : Vec i.val) (r : Vec n) (b : B) :
    Builds (coord n) (single (fun y => query f t z i j y v r b)) (testCost n c) :=
  ((inject_cost f z i j v r b).call (public_layout f) h).bound
    (Nat.add_le_add (Nat.mul_le_mul_right _ (sized f)) le_rfl)

def sampleCost (n c : ℕ) := testCost n c + 0 + 1

theorem sample_cost (t : Public f → Bool) (h : Builds (publicCode f) (single t) c)
    (p : Focus f k) (l : Fin n) (z : Vec k) :
    Signal (coord n) (sampleCost n c) (fun y =>
      view (pred (query f t p.z p.i p.j) p.q.polarity p.q.forced y p.q.history)
        p.q.table p.q.guess l z) := by
  let a : Bool → Bool → Bool := fun e _ => bit
    ((if e = p.q.polarity then p.q.forced else p.q.forced + 1) - affine p.q.guess z)
  exact Builds.gate (c:=testCost n c) (d:=0) a
    (query_cost f t h p.z p.i p.j p.q.history (row p.q.table z + basis l) p.q.forced)
    (Builds.const false)

end SSEID.Hill
end
