import Paper.RegisterCan

/-! # Reusing a procedure in a larger context -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {Γ : View X} {Δ : View Y} {Θ : View Z}

structure Query (Δ : View Y) (Γ : View X) where
  atPoint : Y → X
  same : ∀ y, Γ.size (atPoint y) = Δ.size y
  read : Can Δ (fun y => Γ.tag (atPoint y))
  layers : ℕ
  scope : ∀ y, (Δ.env y).drop layers = Γ.env (atPoint y)

def Term.above (u : Term) : ℕ → Term
  | 0 => u
  | n+1 => .outer (u.above n)

theorem Run.above {m x y : ℕ} {E F : Env} {u : Term} (k : ℕ)
    (h : Run m F u x y) (e : E.drop k = F) : Run m E (u.above k) x y := by
  subst F
  induction k generalizing E with
  | zero => simpa [Term.above] using h
  | succ k ih =>
    apply Run.outer
    apply ih
    simpa [List.drop_one] using (show Run m ((E.drop 1).drop k) u x y by
      rw [List.drop_drop,Nat.add_comm 1];exact h)

instance : CoeFun (Query Δ Γ) (fun _ => Y → X) := ⟨Query.atPoint⟩

theorem Small.pull (p : Small Γ.size f) (u : Query Δ Γ) :
    Small Δ.size (fun y => f (u y)) := by
  obtain ⟨r,h⟩ := p
  exact ⟨r,fun y => by rw [← u.same];exact h (u y)⟩

theorem Can.pull (p : Can Γ f) (u : Query Δ Γ) :
    Can Δ (fun y => f (u y)) := by
  obtain ⟨v,r,h,k⟩ := p.programs
  obtain ⟨w,s,j,l⟩ := u.read.programs
  exact of_run (j.add (h.pull u)) fun y =>
    .bind ((l y).mono (Nat.le_add_right ..)) (((k (u y)).above u.layers (u.scope y)).mono (Nat.le_add_left ..))

def Query.id (Γ : View X) : Query Γ Γ := ⟨fun x => x,fun _ => rfl,.tag,0,fun _ => rfl⟩

def Query.comp (u : Query Δ Γ) (v : Query Θ Δ) : Query Θ Γ :=
  ⟨fun z => u (v z),fun z => (u.same _).trans (v.same z),u.read.pull v,v.layers+u.layers,
    fun z => by rw [← List.drop_drop,v.scope,u.scope]⟩

def View.sub (Γ : View X) (S : X → Prop) : View {x // S x} :=
  ⟨fun x => Γ.size x,fun x => Γ.tag x,Γ.bound.after Subtype.val,fun x => Γ.env x⟩

def Query.incl (Γ : View X) (S : X → Prop) : Query (Γ.sub S) Γ :=
  ⟨Subtype.val,fun _ => rfl,.tag,0,fun _ => rfl⟩

theorem Can.branch {S : X → Prop} (k : Can Γ a) (s : ∀ x, S x ↔ a x=0)
    (h : Can (Γ.sub S) fun x => f x) (g : Can (Γ.sub (fun x => ¬ S x)) fun x => f x) :
    Can Γ f := by
  obtain ⟨u,p,i⟩ := k
  obtain ⟨v,q,j⟩ := h
  obtain ⟨w,r,l⟩ := g
  refine ⟨.zero u v w,p+q+r,fun x => ?_⟩
  rw [eval_add,eval_add]
  have t := (i x).mono (Nat.pow_le_pow_right (show (0:ℕ)<2 by decide)
    (show p.eval (Γ.size x) ≤ p.eval (Γ.size x)+q.eval (Γ.size x)+r.eval (Γ.size x) by omega))
  by_cases e : S x
  · rw [(s x).mp e] at t
    refine .yes t ((j ⟨x,e⟩).mono (Nat.pow_le_pow_right (by decide) ?_))
    show q.eval (Γ.size x) ≤ _
    omega
  · refine .no t (mt (s x).mpr e) ((l ⟨x,e⟩).mono (Nat.pow_le_pow_right (by decide) ?_))
    exact Nat.le_add_left ..

end WilliamsSSE.Paper.Machine
end
