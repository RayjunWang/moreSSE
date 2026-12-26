import Paper.RegisterChain

/-! # Deterministic bit access to each intermediate basis -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Stairs
variable {T U : ∀ x, Board (n x)} {l k : X → ℕ}

theorem Entries.blocks (p : Entries Γ T) (q : Entries Γ U)
    (r : Can Γ n) (v : Short Γ n) (t : Can Γ k) :
    Entries Γ (fun x => parts (T x) (U x) (k x)) := by
  have s := p.pow t r
  have w := Signed.natural (s.det r v.bound).abs
  exact q.join (s.join ((Entries.one (n:=n)).smul w) r) r

theorem Entries.middle (p : Entries Γ T) (q : Entries Γ U)
    (r : Can Γ n) (v : Short Γ n) (t : Can Γ k)
    (j : Can Γ fun x => (T x).det.natAbs) (u : ∀ x, (T x).det≠0) :
    Entries Γ (fun x => baseAt (T x) (U x) (k x)) := by
  refine (p.blocks q r v t).triangular (u:=fun x => scalarIndex (n x))
    (r.add (r.add r)) v j t (fun x => Int.natAbs_ne_zero.mpr (u x))
    ?_ (fun _ => parts_scalar _)
  intro Y Δ w i c
  exact (r.pull w).add ((r.pull w).add c.can)

theorem Entries.ladder (p : Entries Γ T) (q : Entries Γ U)
    (r : Can Γ n) (v : Short Γ n) (t : Can Γ k) (a : Can Γ l)
    (j : Can Γ fun x => (T x).det.natAbs) (u : ∀ x, (T x).det≠0) :
    Entries Γ (fun x => Machine.ladder (T x) (U x) (l x) (k x)) := by
  have h := p.middle q r v t j u
  intro Y Δ w i b z s
  refine (Signed.choose (t.pull w).zero (Entries.one (n:=n) w z s)
    (Signed.choose ((t.pull w).eq (a.pull w)) (q w z s) (h w z s))).congr fun y => ?_
  simp only [Machine.ladder]
  split
  · rfl
  split <;> rfl

end WilliamsSSE.Paper.Machine
end
