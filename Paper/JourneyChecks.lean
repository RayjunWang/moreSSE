import Paper.JourneySize

/-! # Graph edges and zero padding use only accessible entries -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}
open Matrix Williams Williams.PositiveDelay
namespace Journey
variable {m d r k l u v b c h : X → ℕ}
  {A : ∀ x, Matrix (Fin (m x)) (Fin (m x)) ℕ}
  {i j : ∀ x, Point (m x) (b x)}

theorem Qty.fields (p : Qty Γ m) (q : Qty Γ b)
    (w : Named Γ (fun x => keys (m x) (b x)) i) :
    Entries Γ (fun x => first (i x)) ∧ Entries Γ (fun x => last (i x)) := by
  let K := fun x => Numbers.fin (Address.labels (m x) (2^b x))
  have f := Named.split (A:=K) (B:=K) w (p.labels q)
  have a : Index Γ (fun x => (i x).1) := f.1
  have c : Index Γ (fun x => (i x).2) := f.2
  exact ⟨a.matrix q.power p.can p.short,c.matrix q.power p.can p.short⟩

theorem Qty.dest (p : Qty Γ m) (q : Qty Γ b)
    (w : Named Γ (fun x => keys (m x) (b x)) i) :
    Entries Γ (fun x => Journey.dest (i x)) :=
  let f := p.fields q w
  f.2.mul f.1 p.can

theorem good {G : ∀ x, Matrix (Fin (m x)) (Fin (n x)) ℤ} (p : Can Γ m)
    (q : Can Γ n) (g : Entries Γ G) : Test Γ (fun x => Good (G x)) := by
  unfold Good
  refine p.allFin ?_
  intro Y Δ w i e
  refine (q.pull w).allFin ?_
  intro Z Θ v j t
  exact (Signed.lit 0).le (g (w.comp v) (e.pull v) t)

theorem Qty.edges (p : Qty Γ m) (q : Qty Γ b) (t : Prop) :
    Edges Γ (fun x => keys (m x) (b x)) (fun _ => Edge t) := by
  intro Y Δ w i j u v
  have a := p.pull w
  have g := q.pull w
  have f := a.fields g v
  have h := (a.dest g u).test (f.1.mul f.2 a.can) a.can a.can
  exact h.and ((Test.const t).imp ((good a.can a.can f.1).and (good a.can a.can f.2)))

theorem embed_reads (e : ∀ x, r x ≤ m x) : Entries Γ (fun x => embed (e x)) := by
  intro Y Δ v i j u z
  have p : Index Δ (fun y => Fin.castLE (e (v y)) (j y)) := z
  exact Signed.choose (p.eq u) (.lit 1) (.lit 0)

end Journey

end WilliamsSSE.Paper.Machine
end
