import Paper.ParallelPowers

/-! # Three parallel edges in an elementary presentation of a mixing graph -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Parallel
open Williams Williams.Components WilliamsSSE.Marker Matrix
open Classical
variable {I : Type} [Fintype I] [DecidableEq I] {A : Matrix I I ℕ}
  {x y : I} {k n p : ℕ}

def Triple (A : Matrix I I ℕ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (B : Matrix J J ℕ)
    (P : Matrix I J ℕ) (u v : J), Action.Word A B P ∧ Marker.Full B ∧ 3 ≤ B u v

theorem shorten (h : Marker.Full A) (r : ∀ n, 0 < n → n ≤ k → (A^n) x x = 0)
    (u : 3 ≤ (A^(k+1)) x y) : Triple A := by
  induction k generalizing I with
  | zero =>
    rw [pow_one] at u
    exact ⟨I,_,_,A,_,x,y,Action.Word.delay A 0,h,u⟩
  | succ k ih =>
    have b := r (k+1) (by omega) le_rfl
    have d := enter_last b u
    have z (n : ℕ) (p : 0 < n) (q : n ≤ k) : (next A x ^ n) none none = 0 := by
      cases n with
      | zero => omega
      | succ i => rw [returns,r _ p (by omega)]
    have w : 3 ≤ (next A x ^ (k+1)) none (some ⟨y,d⟩) := by rw [advance b]; exact u
    obtain ⟨J,m,f,B,P,i,j,t,s,g⟩ := ih (full h x) z w
    have e := Action.Word.step (take A x) (send A x) (product A x) rfl
    exact ⟨J,m,f,B,_,i,j,e.join t,s,g⟩

theorem triple [Nonempty I] (h : Marker.Full A) : Triple A := by
  obtain ⟨p,hp,w⟩ := h
  let s : Marker.Full A := ⟨p,hp,w⟩
  obtain ⟨i,j,e,_,n,a,z⟩ := s.start (p*3)
  obtain ⟨t⟩ := Marker.extend s e z
  have u : 3 ≤ (t.graph^(p*3+1)) t.u t.b := by
    rw [point_power t.project t.into]
    exact w.many s.live 2 le_rfl _ _
  obtain ⟨J,m,f,B,P,v,y,r,b,q⟩ := shorten t.full
    (fun _ d g => t.no_return d (g.trans a)) u
  obtain ⟨W,g⟩ := t.route
  exact ⟨J,m,f,B,_,v,y,g.join r,b,q⟩

end WilliamsSSE.Paper.Parallel
end
