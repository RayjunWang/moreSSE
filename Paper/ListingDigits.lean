import Paper.ListingParity

/-! # Uniform primitive recursive verification of residue-vector equations -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Listing
open Williams Williams.Components Primrec Checks
open Signed (Mat)
open Relation
variable {α β : Type} [Primcodable α] [Primcodable β]
  {N m n r k d i j : ℕ} {A : Mat m m}
  {v x y z w : List ℕ}

variable {a b c f l j₀ : α → ℕ} {P : Family a a}
  {X Y : (x : α) → SG.Vector (b x)}
  {u v₀ w₀ : α → List ℕ} {T : α → List (List ℕ)}

def Numeric (X : (x : α) → SG.Vector (b x)) :=
  ∃ g : α × ℕ → ℕ, Primrec g ∧ ∀ x (j : Fin (b x)), (X x j).val = g (x,j.val)

theorem Numeric.get (b : α → ℕ) (hu : Primrec u) :
    Numeric (fun x => readVec (b x) (u x)) :=
  ⟨_,nat_mod.comp ((list_getD 0).comp (hu.comp fst) snd) (succ.comp snd),fun _ _ => rfl⟩

theorem Numeric.sum (hx : Numeric X) (hy : Numeric Y) :
    Numeric (fun x => X x + Y x) := by
  obtain ⟨u,s,p⟩ := hx
  obtain ⟨v,t,q⟩ := hy
  exact ⟨_,nat_mod.comp (nat_add.comp s t) (succ.comp snd),fun x i =>
    by simp only [Pi.add_apply,Fin.val_add,p,q]⟩

theorem Numeric.equal (hb : Primrec b) (hx : Numeric X) (hy : Numeric Y) :
    PrimrecPred (fun x => X x = Y x) := by
  obtain ⟨u,s,p⟩ := hx
  obtain ⟨v,t,q⟩ := hy
  refine (primAll (P:=fun x i => u (x,i) = v (x,i)) hb (Primrec.eq.comp s t)).of_eq ?_
  intro x
  constructor
  · exact fun g => funext fun i => Fin.ext (by rw [p,q];exact g _ i.isLt)
  intro g i e
  have y := p x ⟨i,e⟩
  rw [g,q] at y
  exact y.symm

theorem hot_prim (ha : Primrec a) (hc : Primrec c) :
    PrimrecPred (fun x => Hot (a x) (c x)) :=
  primEx (P:=fun x i => a x * 2^(i+1) = c x) hc (Primrec.eq.comp
    (nat_mul.comp (ha.comp fst) (Arithmetic.exp_prim.comp (Primrec.const 2) (succ.comp snd)))
    (hc.comp fst))

theorem Numeric.swap (b : α → ℕ) (ha : Primrec a) :
    Numeric (fun x => SG.sign (b x) (a x + 1)) := by
  classical
  have h : PrimrecPred (fun x : α × ℕ => Hot (a x.1+1) (x.2+1)) :=
    hot_prim (succ.comp (ha.comp fst)) (succ.comp snd)
  exact ⟨_,Primrec.ite h (nat_div.comp (succ.comp snd) (Primrec.const 2)) (Primrec.const 0),
    fun _ _ => sign_val _ _⟩

def residue (c a : ℕ) : Fin (a+1) := ⟨c%(a+1),Nat.mod_lt _ a.succ_pos⟩

theorem Numeric.turn (b : α → ℕ) (ha : Primrec a) (hc : Primrec c) :
    Numeric (fun x => SG.rotation (b x) (a x+1) (residue (c x) (a x))) := by
  have h : PrimrecPred (fun x : α × ℕ => a x.1+1=x.2+1) :=
    Primrec.eq.comp (succ.comp (ha.comp fst)) (succ.comp snd)
  exact ⟨_,Primrec.ite h ((nat_mod.comp hc (succ.comp ha)).comp fst) (Primrec.const 0),
    fun _ _ => turn_val _ _⟩

end WilliamsSSE.Paper.Listing
end
