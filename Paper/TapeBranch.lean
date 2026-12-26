import Paper.TapeArithmetic

/-! # Conditional evaluation on two restricted families -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

def restrict (s : List (X → ℕ)) (P : X → Prop) :=
  s.map (· ∘ (Subtype.val : Subtype P → X))

@[simp] theorem atX_restrict (P : X → Prop) (x : Subtype P) :
    atX (restrict s P) x = atX s x.val := by
  simp [atX,restrict,Function.comp_def]

theorem Work.branch (v : Easy n s f) (h : Safe n s)
    (p : Work (n ∘ Subtype.val) (restrict s (fun x => f x=0))
      (restrict t (fun x => f x=0)))
    (q : Work (n ∘ Subtype.val) (restrict s (fun x => f x≠0))
      (restrict t (fun x => f x≠0))) :
    Work n s t := by
  obtain ⟨u,k,⟨P,d⟩,e⟩ := (Work.drop (h.extend Subtype.val)
    (f ∘ Subtype.val)).thenDo p
  obtain ⟨w,l,⟨Q,r⟩,b⟩ := (Work.drop (h.extend Subtype.val)
    (f ∘ Subtype.val)).thenDo q
  refine (v.run h).thenDo ⟨.branch 0 .nonempty w u,
    fun x => 2^P.eval (n x) + 2^Q.eval (n x),
    Small.add ⟨P,fun _ => le_rfl⟩ ⟨Q,fun _ => le_rfl⟩,fun x => ?_⟩
  by_cases a : f x=0
  · refine .no (by simp [Peek.eval,a]) ?_
    have j := (e ⟨x,a⟩).mono ((d _).trans (Nat.le_add_right _ (2^Q.eval (n x))))
    simpa [restrict,atX,Function.comp_def] using j
  refine .yes (by simp [Peek.eval,a]) ?_
  have j := (b ⟨x,a⟩).mono ((r _).trans (Nat.le_add_left _ (2^P.eval (n x))))
  simpa [restrict,atX,Function.comp_def] using j

theorem Easy.branch (v : Easy n s a) (h : Small n f)
    (p : Safe n s → Easy (n ∘ Subtype.val) (restrict s (fun x => a x=0))
      (f ∘ Subtype.val))
    (q : Safe n s → Easy (n ∘ Subtype.val) (restrict s (fun x => a x≠0))
      (f ∘ Subtype.val)) : Easy n s f :=
  ⟨h,fun hs => Work.branch v hs ((p hs).run (hs.extend _)) ((q hs).run (hs.extend _))⟩

theorem Easy.ite (v : Easy n s a) (b : Easy n s f) (c : Easy n s g) :
    Easy n s fun x => if a x=0 then f x else g x := by
  refine v.branch ((b.bound.add c.bound).mono (fun x => ?_)) (fun h => ?_) (fun h => ?_)
  · split <;> omega
  · exact (b.extend _ h).congr fun x => (if_pos x.property).symm
  exact (c.extend _ h).congr fun x => (if_neg x.property).symm

theorem Easy.dec (v : Easy n s f) : Easy n s fun x => f x-1 := by
  refine v.branch (v.bound.mono (fun _ => Nat.sub_le ..)) (fun h => ?_) (fun h => ?_)
  · exact (lit 0).congr fun x => by simp [x.property]
  have g := v.extend (Subtype.val (p:=fun x => f x≠0)) h
  exact ⟨g.bound.mono (fun _ => Nat.sub_le ..),fun u =>
    (g.run u).thenDo (.dec g.bound u (fun x => Nat.pos_of_ne_zero x.property))⟩

end Bit

end WilliamsSSE.Paper.Machine
end
