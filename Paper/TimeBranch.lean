import Paper.TimeQuick

/-! # Charging both branches by a uniform polynomial -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Fast
open Polynomial
open Machine (Small)
open Machine.Bit
variable {X Y Z : Type} {n f g a b : X → ℕ}
variable {s t r : List (X → ℕ)} {c d : X → ℕ} {m : ℕ}

theorem Work.branch (v : Quick n s f) (h : Safe n s)
    (p : Work (n ∘ Subtype.val) (restrict s (fun x => f x=0))
      (restrict t (fun x => f x=0)))
    (q : Work (n ∘ Subtype.val) (restrict s (fun x => f x≠0))
      (restrict t (fun x => f x≠0))) :
    Work n s t := by
  obtain ⟨u,k,⟨P,d⟩,e⟩ := (Work.drop (h.extend Subtype.val)
    (v.bound.after _)).thenDo p
  obtain ⟨w,l,⟨Q,r⟩,b⟩ := (Work.drop (h.extend Subtype.val)
    (v.bound.after _)).thenDo q
  refine (v.run h).thenDo ⟨.branch 0 .nonempty w u,
    fun x => P.eval (n x) + Q.eval (n x)+1,
    ⟨P+Q+1,fun _ => by simp⟩,fun x => ?_⟩
  by_cases a : f x=0
  · refine .no (by simp [Peek.eval,a]) ?_
    have j := (e ⟨x,a⟩).mono ((d _).trans (Nat.le_add_right _ (Q.eval (n x))))
    simpa [restrict,atX,Function.comp_def] using j
  refine .yes (by simp [Peek.eval,a]) ?_
  have j := (b ⟨x,a⟩).mono ((r _).trans (Nat.le_add_left _ (P.eval (n x))))
  simpa [restrict,atX,Function.comp_def] using j

theorem Quick.branch (v : Quick n s a) (h : Small n f)
    (p : Safe n s → Quick (n ∘ Subtype.val) (restrict s (fun x => a x=0))
      (f ∘ Subtype.val))
    (q : Safe n s → Quick (n ∘ Subtype.val) (restrict s (fun x => a x≠0))
      (f ∘ Subtype.val)) : Quick n s f :=
  ⟨h,fun hs => Work.branch v hs ((p hs).run (hs.extend _)) ((q hs).run (hs.extend _))⟩

theorem Quick.ite (v : Quick n s a) (b : Quick n s f) (c : Quick n s g) :
    Quick n s fun x => if a x=0 then f x else g x := by
  refine v.branch ((b.bound.add c.bound).mono (fun x => ?_)) (fun h => ?_) (fun h => ?_)
  · split <;> omega
  · exact (b.extend _ h).congr fun x => (if_pos x.property).symm
  exact (c.extend _ h).congr fun x => (if_neg x.property).symm

theorem Quick.dec (v : Quick n s f) : Quick n s fun x => f x-1 := by
  refine v.branch (v.bound.mono (fun _ => Nat.sub_le ..)) (fun h => ?_) (fun h => ?_)
  · exact (lit 0).congr fun x => by simp [x.property]
  have g := v.extend (Subtype.val (p:=fun x => f x≠0)) h
  exact ⟨g.bound.mono (fun _ => Nat.sub_le ..),fun u =>
    (g.run u).thenDo (.dec g.bound u (fun x => Nat.pos_of_ne_zero x.property))⟩

end WilliamsSSE.Paper.Fast
end
