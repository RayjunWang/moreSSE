import Paper.AddressGraph

/-! # A complete implicit search with explicit stack and transition bounds -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Address
variable {q k m n N s : ℕ} {α : Type}
open Matrix Forms
variable {X Y : Tuple (Option (Fin s)) n} {A B : Forms.Square n}
open Search
variable {d δ : ℕ} {w : Option (Fin s) → ℤ} {P Q : Local.Mat n}

open WilliamsSSE.Paper.Search.Task
variable {g K H a b c : ℕ}

def choose (w : Option (Fin s) → ℤ) (d g : ℕ) (X Y : Tuple (Option (Fin s)) n) :=
  let N := Local.total n (Forms.limit s n g) d (inputHeight X Y)
  reachable (graph w d n N) (addr N X) (addr N Y)

theorem recognizes (a : Local.Captured w d (Forms.limit s n g) X) :
    choose w d g X Y = true ↔ Local.Isomorphic w X Y := by
  obtain ⟨_,x,y⟩ := inputHeight_size X Y
  exact (reachable_iff (graph w d n _) (addr _ X) (addr _ Y)).trans (characterize rfl a x y)

def exponent (s n a b c : ℕ) := tupleBits s n (Local.totalBits s n a b c)
def tape (u : ℕ) := 6*(u+3)*(u+1)

theorem resources (p : Local.Captured w d (Forms.limit s n g) X)
    (x : Vertex H X) (y : Vertex H Y) (u : Forms.Fits g c)
    (v : Forms.Fits d a) (z : Forms.Fits H b) :
    let N := Local.total n (Forms.limit s n g) d H
    let m := vertices s n N - 1
    let r := Nat.clog 2 m
    let e := graph w d n N
    let i := addr N X
    let j := addr N Y
    let k := tape (exponent s n a b c)
    ∃ q : Bool, (q = true ↔ Local.Isomorphic w X Y) ∧
      ∃ t, t < 2^k ∧ (step e)^[t] (call r m i j,[]) = (ret q,[]) ∧
        ∀ l, l ≤ t → Search.Fits r m ((step e)^[l] (call r m i j,[])) := by
  intro N m r e i j k
  have size : vertices s n N ≤ 2^exponent s n a b c := by
    rw [count_vertices]
    exact (Local.total_bits w n u v z).1
  obtain ⟨q,h,t,l,f,o⟩ := exact_resources e m i j
  have h' : q=true ↔ Relation.ReflTransGen (edges e) i j := by
    exact h.trans (Search.finite (g:=edges e) (x:=i) (y:=j) m
      (by rw [Fintype.card_fin];unfold m;omega)).symm
  have bound := exponential _ m _ size (by unfold m;omega)
  exact ⟨q,h'.trans (characterize rfl p x y),t,
    l.trans_le (Nat.pow_le_pow_right (by decide) bound),f,o⟩

end WilliamsSSE.Paper.Address
