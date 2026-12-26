import Paper.CollectQuotient

/-! # Every equality in the stable Steinberg group appears in a finite stage -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

variable {N : ℕ}

def unit (i j : ℕ) (a : RingAt N) : (Classes N)ˣ where
  val := atom i j a
  inv := atom i j (-a)
  val_inv := by rw [← atom_sum,add_neg_cancel,atom_zero]
  inv_val := by rw [← atom_sum,neg_add_cancel,atom_zero]

def roots (N : ℕ) : Roots (RingAt N) (Classes N)ˣ where
  x := unit
  add := fun _ a b => Units.ext (atom_sum _ _ a b)
  apart := by
    intro i j k l ij kl il jk a b
    apply Units.ext
    change atom i j a * atom k l b = atom k l b * atom i j a
    obtain ⟨x,rfl⟩ := onto N a
    obtain ⟨y,rfl⟩ := onto N b
    rw [atom_code,atom_code,← mark_mul,← mark_mul]
    exact mark_eq.mpr (derive_apart N x y ij kl il jk)
  chain := by
    intro i j k ij jk ik a b
    apply Units.ext
    change atom i j a * atom j k b = atom i k (a*b) * (atom j k b * atom i j a)
    obtain ⟨x,rfl⟩ := onto N a
    obtain ⟨y,rfl⟩ := onto N b
    simp only [← times_value,atom_code,← mark_mul]
    exact mark_eq.mpr (derive_chain N x y ij jk ik)

def descend (N : ℕ) : St (RingAt N) →* (Classes N)ˣ :=
  Stable.lift (roots N) (fun i a => Units.ext (atom_diag i a))

theorem descend_root (N i j : ℕ) (a : Terms) :
    (descend N (root i j (value N a))).val = mark N (letter i j a) := by
  rw [descend, Stable.lift_root]
  exact atom_code N i j a

theorem descend_word (N : ℕ) (w : Script) : (descend N (run N w)).val = mark N w := by
  induction w with
  | nil => rw [run,map_one]; rfl
  | cons t w h =>
    obtain ⟨i,j,a⟩ := t
    rw [run,map_mul,Units.val_mul,descend_root,h,← mark_mul]
    rfl

theorem derives_iff (N : ℕ) (u v : Script) : Derived N u v ↔ run N u = run N v := by
  refine ⟨Derived.sound, fun e => mark_eq.mp ?_⟩
  rw [← descend_word,← descend_word,e]

end WilliamsSSE.Paper.CentralWord
end
