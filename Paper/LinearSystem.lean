import Paper.LinearSpan

/-! # Computing generators of a homogeneous equality of nonnegative maps -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.LinearSets
open Finset
variable {I J K : Type} {M N : Type} [AddCommMonoid M] [AddCommMonoid N]

variable [Fintype I] [DecidableEq I] [Fintype J]


def atom (i : I) : I → ℕ := fun j => if i = j then 1 else 0

theorem assemble_atoms (x : I → ℕ) : ∑ i, x i • atom i = x := by
  ext j
  simp [atom,Finset.sum_apply,mul_ite]

abbrev System (I J : Type) := (I → ℕ) →+ (J → ℕ)

variable (f g : System I J)

omit [Fintype J] in
theorem expand (x : I → ℕ) (j : J) : f x j = ∑ i, x i * f (atom i) j := by
  have t := congrArg (fun y => f y j) (assemble_atoms x)
  simpa only [map_sum,map_nsmul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using t.symm

def row (j : J) (i : I) : ℤ := (f (atom i) j : ℤ) - g (atom i) j
def rows : Finset (I → ℤ) := univ.image (row f g)

theorem rows_iff (x : I → ℕ) : Cone.solves (rows f g) x ↔ f x = g x := by
  have one (j : J) : Cone.value (row f g j) x = 0 ↔ f x j = g x j := by
    rw [expand f,expand g]
    simp only [Cone.value,row,sub_mul,sum_sub_distrib,sub_eq_zero]
    simp_rw [mul_comm (_ : ℤ) (x _ : ℤ)]
    norm_cast
  simp only [Cone.solves,rows,forall_mem_image,mem_univ,forall_const,one,funext_iff]

def coeff : ℕ := ∑ i, ∑ j, (f (atom i) j + g (atom i) j)

theorem bound_rows (w : I → ℤ) (p : w ∈ rows f g) : Cone.Bound w (coeff f g) := by
  obtain ⟨j,_,rfl⟩ := mem_image.mp p
  intro i
  have t : f (atom i) j + g (atom i) j ≤ coeff f g :=
    (single_le_sum (f:=fun a => f (atom i) a + g (atom i) a)
      (fun _ _ => Nat.zero_le _) (mem_univ j)).trans
    (single_le_sum (f:=fun b => ∑ a, (f (atom b) a + g (atom b) a))
      (fun _ _ => Nat.zero_le _) (mem_univ i))
  unfold row
  rw [abs_le]
  omega

def width : ℕ := Cone.cap (Fintype.card I) (coeff f g) (Fintype.card J)

theorem generated {x : I → ℕ} (h : f x = g x) :
    Cone.Made (Cone.solves (rows f g)) (width f g) x := by
  have z : (rows f g).card ≤ Fintype.card J := card_image_le.trans_eq card_univ
  exact Cone.bounded _ z (bound_rows f g) le_rfl ((rows_iff f g x).mpr h)

def box (I : Type) [Fintype I] [DecidableEq I] (c : ℕ) : Finset (I → ℕ) :=
  univ.map (⟨fun z i => (z i).val,fun _ _ h => funext fun i => Fin.ext (congrFun h i)⟩ :
    (I → Fin (c+1)) ↪ (I → ℕ))

def solutions (f g : System I J) : Finset (I → ℕ) :=
  (box I (width f g)).filter fun x => f x = g x

theorem solutions_iff {x : I → ℕ} :
    x ∈ solutions f g ↔ Cone.Limit x (width f g) ∧ f x = g x := by
  rw [solutions,mem_filter]
  apply and_congr_left
  intro _
  constructor
  · intro h
    obtain ⟨z,_,rfl⟩ := mem_map.mp h
    exact fun i => Nat.le_of_lt_succ (z i).isLt
  · intro h
    exact mem_map.mpr ⟨fun i => ⟨_,Nat.lt_succ_of_le (h i)⟩,mem_univ _,rfl⟩

omit [DecidableEq I] [Fintype I] in
theorem combine_span {v : J → I → ℕ} {s : Finset (I → ℕ)}
    (a : J → ℕ) (h : ∀ i, Span s (v i)) : Span s (Cone.mix v a) := by
  have e : Cone.mix v a = ∑ j, a j • v j := by
    ext i
    simp [Cone.mix,Finset.sum_apply]
  rw [e]
  exact .sum _ _ fun i _ => (h i).scale _

theorem span_iff {x : I → ℕ} : Span (solutions f g) x ↔ f x = g x := by
  constructor
  · intro h
    induction h with
    | zero => simp
    | gen p => exact ((solutions_iff f g).mp p).2
    | add _ _ a b => rw [map_add,map_add,a,b]
  · intro h
    classical
    obtain ⟨a,rfl⟩ := (generated f g h).decompose
    let S := Cone.Piece (Cone.solves (rows f g)) (width f g)
    have step (t : S) : Span (solutions f g) (Cone.read t) :=
      .gen ((solutions_iff f g).mpr ⟨Cone.fits t,(rows_iff f g _).mp (Cone.ok t)⟩)
    exact combine_span a step

end WilliamsSSE.Paper.LinearSets
