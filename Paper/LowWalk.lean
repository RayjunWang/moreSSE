import Paper.LowTriplet

/-! # Summing over closed walks with independent half-edge labels -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.LowPeriods
open Williams.PositiveDelay WilliamsSSE.Signed WilliamsSSE.Orders WilliamsSSE.Periods
open WilliamsSSE.Patterns WilliamsSSE.Orbits Matrix Finset
open scoped Fin.CommRing Fin.NatCast Classical
variable {m n d : ℕ} {P : Mat m n} {Q : Mat n m}
variable {X : Type} [AddCommMonoid X]

abbrev Letters (P : Mat m n) (Q : Mat n m) (i j : Fin m) (k : Fin n) :=
  Fin (P i k) × Fin (Q k j)

def arc (P : Mat m n) (Q : Mat n m) (i j : Fin m) (k : Fin n) (a : Letters P Q i j k) :
    Edge P Q := ⟨i,k,j,a.1,a.2,a.1.isLt,a.2.isLt⟩

def pack (x : Edge P Q) {i : Fin m} (h : x.dst=i) : Letters P Q x.src i x.mid :=
  (⟨x.a,x.ha⟩,⟨x.b,h ▸ x.hb⟩)

theorem repack {x : Edge P Q} {i : Fin m} (h : x.dst=i) :
    arc P Q x.src i x.mid (pack x h) = x := by subst i;rfl

theorem closed_sum [NeZero d] {T : Type} [Fintype T]
    (f : T → Track d P Q) (c : ∀ z, Closed (f z))
    (g : ∀ x : Track d P Q, Closed x → T)
    (l : ∀ z, g (f z) (c z) = z) (r : ∀ x p, f (g x p)=x)
    (w : Track d P Q → X) (h : ∀ x, ¬ Closed x → w x=0) :
    (∑ x, w x) = ∑ z, w (f z) := by
  have t : Function.Injective f := by
    intro i j e
    have a : ∀ x y (u : Closed x) (v : Closed y), x=y → g x u = g y v := by
      rintro _ _ _ _ rfl
      rfl
    exact (l i).symm.trans ((a _ _ (c i) (c j) e).trans (l j))
  symm
  apply Fintype.sum_of_injective f t
  · exact fun x s => h x fun p => s ⟨_,r x p⟩
  exact fun _ => rfl

abbrev Fixed (P : Mat m n) (Q : Mat n m) := Σ z : Fin m × Fin n, Letters P Q z.1 z.1 z.2

def one (z : Fixed P Q) : Track 1 P Q := fun _ => arc P Q z.1.1 z.1.1 z.1.2 z.2

theorem sum_one (w : Track 1 P Q → X) (h : ∀ x, ¬Closed x → w x=0) :
    (∑ x, w x) = ∑ i, ∑ k, ∑ a, w (fun _ => arc P Q i i k a) := by
  have c (z : Fixed P Q) : Closed (one z) := fun _ => rfl
  let g (x : Track 1 P Q) (p : Closed x) : Fixed P Q :=
    ⟨((x 0).src,(x 0).mid),pack (x 0) (p 0)⟩
  have r (x : Track 1 P Q) (p : Closed x) : one (g x p) = x := by
    funext i
    rw [Subsingleton.elim i 0]
    exact repack (x:=x 0) (p 0)
  rw [closed_sum (P:=P) (Q:=Q) (T:=Fixed P Q) one c g (fun _ => rfl) r w h,Fintype.sum_sigma]
  rw [Fintype.sum_prod_type]
  rfl

end WilliamsSSE.Paper.LowPeriods
end
