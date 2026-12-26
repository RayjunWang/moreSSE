import Paper.TapeLift

/-! # One stack among a fixed list of stacks -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Machine
open Polynomial
variable {X Y Z : Type} {n f g a b : X → ℕ}
namespace Bit
variable {m b d i j k x y z : ℕ} {s t r : List ℕ} {p q : Cmd}
variable {S T : ℕ → List ℕ} {c : Bool → Cmd}

def Slot (i : ℕ) (S : ℕ → List ℕ) : Prop :=
  ∃ a b : List ℕ, a.length=i ∧ ∀ x, S x=a++x::b

theorem Slot.head (s : List ℕ) : Slot 0 fun x => x::s :=
  ⟨[],s,rfl,fun _ => rfl⟩

theorem Slot.tail (h : Slot i S) (z : ℕ) : Slot (i+1) fun x => z::S x := by
  obtain ⟨a,b,rfl,h⟩ := h
  exact ⟨z::a,b,rfl,fun x => by simp [h]⟩

theorem Slot.endSlot (s : List ℕ) : Slot s.length fun x => s++[x] :=
  ⟨s,[],rfl,fun _ => rfl⟩

theorem Slot.append (h : Slot i S) (t : List ℕ) : Slot i fun x => S x++t := by
  obtain ⟨a,b,rfl,h⟩ := h
  exact ⟨a,b++t,rfl,fun x => by simp [h]⟩

theorem Slot.atPos (h : Slot i S) (x : ℕ) : get (S x) i = x := by
  obtain ⟨a,b,rfl,h⟩ := h
  simp [get,h]

theorem Slot.size (h : Slot i S) (x : ℕ) : (S x).length=(S 0).length := by
  obtain ⟨a,b,rfl,h⟩ := h
  simp [h]

theorem Slot.put {u : Bool} (h : Slot i S) (q : top u x≤m) :
    Exec m (.push i u) (S x) (S (top u x)) := by
  obtain ⟨a,b,rfl,h⟩ := h
  rw [h,h]
  exact .push q

theorem Slot.drop (h : Slot i S) (x : ℕ) : Exec m (.pop i) (S x) (S (x/2)) := by
  obtain ⟨a,b,rfl,h⟩ := h
  rw [h,h]
  exact .pop

def Emit (T : ℕ → List ℕ) (c : Bool → Cmd) : Prop :=
  (∀ x, (T x).length=(T 0).length) ∧
    ∀ (t : List ℕ) (u : Bool) (m x : ℕ), top u x≤m →
      Exec m (c u) (T x++t) (T (top u x)++t)

theorem Slot.emit (h : Slot i S) : Emit S (.push i) :=
  ⟨h.size, fun t _ _ _ a => (h.append t).put a⟩

theorem Emit.double (t : List ℕ) :
    Emit (fun x => x::x::t) (fun u => .seq (.push 0 u) (.push 1 u)) := by
  refine ⟨fun _ => rfl,fun r u m x h => ?_⟩
  exact .seq ((Slot.head (x::(t++r))).put h) (((Slot.head (t++r)).tail _).put h)

end Bit

end WilliamsSSE.Paper.Machine
end
