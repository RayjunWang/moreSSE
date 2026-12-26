import Paper.FramePath
import Paper.FrameCorrect

/-! # The automorphism group at a fixed vertex and sizes of the sign corrections -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Frames
open Matrix WilliamsSSE.Paper.Pivot
variable {I : Type} {m n r t : ℕ}
variable {Y : Z m n} {K : Z n n} {δ : ℤ}
variable {R : Type} [CommRing R] {s : ℕ}
variable {X Y' D : Fin s → Z r r} {P Q : Mat r} {u v : (Mat r)ˣ} {a b : ℕ}
variable {k : ℕ}

def Aut (D : Fin s → Z r r) : Subgroup (Mat r)ˣ where
  carrier := {u | Acts D D u}
  one_mem' := same _
  mul_mem' := Acts.mul
  inv_mem' := Acts.inv

def val (D : Fin s → Z r r) := (Aut D).subtype

theorem as_aut (D : Fin s → Z r r) (l : List (Mat r)ˣ)
    (h : ∀ w ∈ l, Acts D D w ∧ Size a w) :
    ∃ p : List (Aut D), p.length=l.length ∧
      (∀ z ∈ p, Size a (val D z)) ∧ val D p.prod = l.prod := by
  induction l with
  | nil => exact ⟨[],rfl,by simp,by rw [List.prod_nil,List.prod_nil,map_one]⟩
  | cons x l ih =>
    obtain ⟨u,t⟩ := h x List.mem_cons_self
    obtain ⟨p,d,b,e⟩ := ih (fun z v => h z (List.mem_cons_of_mem _ v))
    let y : Aut D := ⟨x,u⟩
    refine ⟨y::p,by simp [d],?_,?_⟩
    · intro z v
      rcases List.mem_cons.mp v with rfl|v
      · exact t
      exact b z v
    rw [List.prod_cons,List.prod_cons,map_mul,e]
    rfl

variable {l : List (Aut D)} {z : Aut D}

theorem product_low (h : ∀ w ∈ l, Size a (val D w)) :
    Size ((r+a)*l.length) (val D l.prod) := by
  have t : ∀ u ∈ l.map (val D), Size a u := by
    intro u e
    obtain ⟨w,p,rfl⟩ := List.mem_map.mp e
    exact h w p
  have i := product_size _ t
  rw [map_list_prod]
  simpa using i

theorem Brief.size (e : Brief l k z) (h : ∀ w ∈ l, Size a (val D w)) :
    Size ((r+a)*k) (val D z) := by
  obtain ⟨p,b,t,rfl⟩ := e
  exact (product_low (l:=p) (a:=a) (fun w q => h w (b.subset q))).mono
    (Nat.mul_le_mul_left _ t)

def correctedBits (r a k : ℕ) := r+(r+((r+a)*k+a)+(r+a)*k)

theorem Adjusted.size (e : Adjusted l k z) (h : ∀ w ∈ l, Size a (val D w)) :
    Size (correctedBits r a k) (val D z) := by
  obtain ⟨u,v,x,p,q,t,rfl⟩ := e
  rw [map_mul,map_mul,map_inv]
  exact ((p.size h).mul (h x t)).mul (q.size h).inv

end WilliamsSSE.Paper.Frames
end
