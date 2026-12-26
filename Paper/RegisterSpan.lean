import Paper.RegisterClosure

/-! # The computed labels generate the entire loop monoid -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
open Address (Label Node tuple matrix)
open Forms (rational)
variable {s n N d : ℕ} {w : Option (Fin s) → ℤ} {u v : Node s n N}
open Address (vertices)
open Routes
variable {o : Node s n N} {t : Ticket n N}
  {B C : Forms.Tuple (Option (Fin s)) n} {P Q : Local.Mat n}

theorem insert_path (p : 0<d) (h : Local.Travel w d N B C P Q)
    (r : Reached w d o (Address.addr N B)) :
    outLabel w d o (Address.addr N B) * P * inLabel w d o (Address.addr N C) ∈
      Submonoid.closure (labelsAt w d o) := by
  induction h with
  | @edge U V A D e =>
    have b := reach_after (.edge e) r
    have h : Local.Adj w d N (tuple (Address.addr N U)) (tuple (Address.addr N V)) A D := by
      rw [Address.tuple_addr e.bounds.1,Address.tuple_addr e.bounds.2]
      exact e
    obtain ⟨t,h₀,rfl,_⟩ := Ticket.realize h
    exact Submonoid.subset_closure ⟨_,_,t,r,b,h₀,rfl⟩
  | join e _ i j =>
    have s := reach_after e r
    exact (collapse (inner_cancel p s) _ _ _ _ ▸
      (Submonoid.mul_mem _ (i r) (j s)))

theorem captures_loop (p : 0<d) (h : Local.Travel w d N B B P Q) :
    P ∈ Submonoid.closure (labelsAt w d (Address.addr N B)) := by
  have v := insert_path (o:=Address.addr N B) p h Relation.ReflTransGen.refl
  rw [(via_self p _ w).1,(via_self p _ w).2,one_mul,mul_one] at v
  exact v

theorem realizes_all (p : 0<d) (h : Local.Travel w d N B C P Q)
    (l : Forms.Vertex N B) (r : Forms.Vertex N C) :
    ∃ k ≤ vertices s n N, Walk (Local.links w d n N) k B C
      (outLabel w d (Address.addr N B) (Address.addr N C))
      (inLabel w d (Address.addr N B) (Address.addr N C)) := by
  have v := rooted_walk p (Address.lift h)
  rwa [Address.tuple_addr l,Address.tuple_addr r] at v

end WilliamsSSE.Paper.Machine
end
