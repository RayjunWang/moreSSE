import Paper.StripEquations
import Paper.ConeChoice

/-! # Using each necessary generator once per level and tag -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Strip
open WilliamsSSE.Paper.Words Matrix Finset
open WilliamsSSE.Signed (Mat)
open scoped Classical
variable {I J K L : Type} [Fintype I]
  {m n r k d a b : ℕ} {A : Mat m m} {B : Mat n n} {U : Mat m n} {V : Mat n m}

namespace Layered
variable {D : Diagram I A B k} (f : Layered D) {c : ℕ}

variable (a : f.Batch d → f.Generator d c → ℕ)


def used (u : (Tag × Fin (k+1)) × f.Generator d c) :=
  ∃ v : f.Batch d, f.key v.val = u.1 ∧ 0 < a v u.2

abbrev Useful := Subtype (f.used a)

def sample (t : f.Useful a) : f.Batch d := t.property.choose

theorem sample_key (t : f.Useful a) : f.key (f.sample a t).val = t.val.1 :=
  t.property.choose_spec.1

theorem sample_pos (t : f.Useful a) : 0 < a (f.sample a t) t.val.2 :=
  t.property.choose_spec.2

theorem bound_used (h : f.Upper d c) : Fintype.card (f.Useful a) ≤ layerCap k c := by
  have p := Fintype.card_le_of_injective
    (Subtype.val : f.Useful a → (Tag × Fin (k+1)) × f.Generator d c) Subtype.val_injective
  have z : Fintype.card Tag = 16 := by
    simp [Tag,Fintype.card_set]
  rw [Fintype.card_prod,Fintype.card_prod,z,Fintype.card_fin] at p
  have x := Cone.size_any (P:=Cone.solves (f.equations d)) (c:=columnCap c) (f.col_size h)
  exact p.trans (Nat.mul_le_mul_left (16*(k+1)) x)

def takePart (u : (Tag × Fin (k+1)) × f.Generator d c) (i : I) : ℕ :=
  if h : f.group d i then if f.key i = u.1 then a ⟨i,h⟩ u.2 else 0 else 0

theorem take_pos {u : (Tag × Fin (k+1)) × f.Generator d c} {i : I}
    (p : 0 < f.takePart a u i) :
    f.group d i ∧ f.key i = u.1 ∧ f.used a u := by
  unfold takePart at p
  split_ifs at p with h e
  · exact ⟨h,e,⟨⟨i,h⟩,e,p⟩⟩
  all_goals omega

def howMany : Rect (f.Useful a) I := of fun t i => f.takePart a t.val i

theorem take_sum (z : f.Generator d c → ℕ) (v : f.Batch d) :
    (∑ t : f.Useful a, z t.val.2 * f.howMany a t v.val) =
      ∑ j, a v j * z j := by
  refine (drop_zero (cut_val (f.used a)) (fun u => z u.2) (fun u => f.takePart a u v.val)
    (fun _ _ e => ⟨(f.take_pos a e).2.2,trivial⟩)).trans ?_
  rw [Fintype.sum_prod_type]
  simp only [takePart,dif_pos v.property, mul_ite,mul_zero]
  rw [sum_comm]
  simp [mul_comm]

def pick (e : f.Row d → f.Col d) : Rect I (f.Useful a) :=
  of fun i t => if h : f.ready d i then Cone.read t.val.2 (e ⟨i,h⟩) else 0

theorem pick_bound (e : f.Row d → f.Col d) (i : I) (t : f.Useful a) :
    f.pick a e i t ≤ columnCap c := by
  simp only [pick,of_apply]
  split_ifs
  · exact Cone.fits _ _
  exact Nat.zero_le _

end Layered

end WilliamsSSE.Paper.Strip
end
