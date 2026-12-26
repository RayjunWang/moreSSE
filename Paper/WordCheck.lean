import Paper.Semilinear

/-! # Recovering a word with the two specified products -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Words
open Williams Williams.Components Williams.PositiveDelay Matrix
open WilliamsSSE.Signed (Mat)
open Finset
variable {m n r k l d : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {P : Mat m n} {Q : Mat n m} {U : Mat n r} {V : Mat r n}


def inspect (B : Mat n n) :
    WilliamsSSE.Word → {m : ℕ} → Mat m m → Finset (Pair m n)
  | [],_,A => initial A B
  | (d,xs,ys)::w,m,A =>
    let R := rectangle m d xs
    let S := rectangle d m ys
    if A = R*S then (inspect B w (S*R)).image (attach R S) else ∅

theorem inspect_nil {z : Pair m n} (p : z ∈ inspect B [] A) : ValidWord ⟨_,A⟩ ⟨_,B⟩ [] := by
  obtain ⟨P,Q⟩ := z
  have t : Products A B 0 P Q := initial_mem.mp p
  cases t
  rfl

theorem inspect_ok {z : Pair m n} {w : WilliamsSSE.Word}
    (h : z ∈ inspect B w A) :
    ValidWord ⟨_,A⟩ ⟨_,B⟩ w ∧ Products A B w.length z.1 z.2 := by
  induction w generalizing m with
  | nil => exact ⟨inspect_nil h,initial_mem.mp h⟩
  | cons a w ih =>
    obtain ⟨d,xs,ys⟩ := a
    rw [inspect] at h
    split at h
    · rename_i e
      obtain ⟨u,p,rfl⟩ := mem_image.mp h
      obtain ⟨v,t⟩ := ih p
      exact ⟨by rw [ValidWord];exact ⟨e,v⟩,by rw [e];exact .cons _ _ t⟩
    exact (notMem_empty _ h).elim

theorem Products.realized (p : Products A B k P Q) :
    ∃ w : WilliamsSSE.Word, w.length = k ∧ (P,Q) ∈ inspect B w A := by
  induction p with
  | nil X => exact ⟨[],rfl,initial_mem.mpr (.nil _)⟩
  | @cons _ d _ _ R S _ _ _ _ ih =>
    obtain ⟨w,e,h⟩ := ih
    refine ⟨(d,Checks.flatten R,Checks.flatten S)::w,by rw [List.length_cons,e],?_⟩
    rw [inspect,Checks.rectangle_flatten,Checks.rectangle_flatten,if_pos rfl]
    exact mem_image_of_mem (attach R S) h

def wordAt (i : ℕ) : WilliamsSSE.Word :=
  (Encodable.decode (α:=WilliamsSSE.Word) i).getD []

def checks (A : Mat m m) (B : Mat n n) (k : ℕ) (z : Pair m n) (i : ℕ) :=
  (wordAt i).length = k ∧ z ∈ inspect B (wordAt i) A

instance checks_dec (z : Pair m n) (i : ℕ) : Decidable (checks A B k z i) := by
  unfold checks; infer_instance

variable {z : Pair m n}
theorem some_check (p : Products A B k z.1 z.2) : ∃ i, checks A B k z i := by
  obtain ⟨w,a,b⟩ := p.realized
  refine ⟨Encodable.encode w,?_⟩
  simpa [checks,wordAt,Encodable.encodek] using And.intro a b

def recover (A : Mat m m) (B : Mat n n) (k : ℕ) (z : Pair m n)
    (p : Products A B k z.1 z.2) : WilliamsSSE.Word := wordAt (Nat.find (some_check p))

theorem recovered (p : Products A B k z.1 z.2) :
    let w := recover A B k z p
    ValidWord ⟨_,A⟩ ⟨_,B⟩ w ∧ w.length = k ∧ z ∈ inspect B w A := by
  have h := Nat.find_spec (some_check p)
  exact ⟨(inspect_ok h.2).1,h⟩

def realize (A : Mat m m) (B : Mat n n) (k : ℕ) (z : Pair m n)
    (p : LinearSets.Member (Strip.productsAt A B k) z) : WilliamsSSE.Word :=
  recover A B k z (Strip.semilinear.mp p)

end WilliamsSSE.Paper.Words

