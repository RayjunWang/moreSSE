import Paper.SftBlock

/-!
# The overlap graph and the code given by successive blocks
-/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Conjugacy.SFT
open scoped Classical
variable {s t : Presentation} {k : ℕ}

def overlap (s : Presentation) (u v : List ℕ) : Prop :=
  u.tail = v.take (width s) ∧ (∀ w ∈ s.2, u.take w.length ≠ w)

def graph (s : Presentation) : Graph where
  V := Index s
  edge i j := overlap s (atIndex s i) (atIndex s j)

theorem has_index (x : X s) (i : ℤ) :
    ∃ j : Index s, atIndex s j = block x.val i (width s + 1) :=
  List.mem_iff_get.mp ((words_iff _ _ _).mpr ⟨block_length _ _ _,block_bound x.property.1 _ _⟩)

def locate (x : X s) (i : ℤ) : Index s := Classical.choose (has_index x i)

theorem locate_eq (x : X s) (i : ℤ) :
    atIndex s (locate x i) = block x.val i (width s+1) :=
  Classical.choose_spec (has_index x i)

def encode (x : X s) : (graph s).X :=
  ⟨locate x,fun i => by
    change overlap s (atIndex s (locate x i)) (atIndex s (locate x (i+1)))
    rw [locate_eq,locate_eq]
    refine ⟨?_,?_⟩
    · rw [block_take (Nat.le_succ _)]
      rfl
    intro w hw
    rw [block_take (Nat.le_succ_of_le (width_le hw))]
    exact x.property.2 i w hw⟩

theorem encode_shift (x : X s) : encode (advance x) = shift (encode x) 1 := by
  apply Subtype.ext
  funext i
  apply atIndex_inj s
  change atIndex s (locate (advance x) i) = atIndex s (locate x (1+i))
  rw [locate_eq,locate_eq,add_comm 1]
  exact block_shift _ _ _

end WilliamsSSE.Paper.Conjugacy.SFT
end
