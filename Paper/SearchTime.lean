import Paper.Packing

/-!
# Exponential time for the oracle reachability computation

The bound counts deterministic stack transitions. Calls to the edge
predicate are indivisible here and are charged separately in the paper.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper

namespace Space
variable {α β : Type*} [Fintype β] {f : α → α} {ok : α → Prop} {a b : α}

theorem Run.time (p : Run f ok a b) (pack : α → β) (h : Set.InjOn pack {s | ok s}) :
    ∃ t, t < Fintype.card β ∧ f^[t] a = b ∧ ∀ i, i ≤ t → ok (f^[i] a) := by
  classical
  obtain ⟨n,e,w⟩ := p
  have q : ∃ n, f^[n] a = b := ⟨n,e⟩
  let t := Nat.find q
  have ht : t ≤ n := Nat.find_min' q e
  have et : f^[t] a = b := Nat.find_spec q
  refine ⟨t,?_,et,fun i hi => w _ (hi.trans ht)⟩
  have stop : Stops f (fun x => x=b) (fun i => f^[i] a) t :=
    ⟨fun i _ => Function.iterate_succ_apply' _ _ _,fun _ hi => Nat.find_min q hi,et⟩
  have u : Function.Injective (fun i : Fin (t+1) => pack (f^[i.val] a)) := by
    intro i j r
    have hi : i.val ≤ t := Nat.lt_succ_iff.mp i.isLt
    have hj : j.val ≤ t := Nat.lt_succ_iff.mp j.isLt
    exact Fin.ext (stop.unique hi hj (h (w _ (hi.trans ht)) (w _ (hj.trans ht)) r))
  have c := Fintype.card_le_of_injective _ u
  rwa [Fintype.card_fin] at c

end Space

namespace Search
open _root_.WilliamsSSE.Paper.Search.Task
variable {v : ℕ}

def bits (v m : ℕ) := 6 * wordSize v m * (Nat.clog 2 m+1)

theorem exact_resources (e : Graph v) (m : ℕ) (x y : Fin v) :
    ∃ b : Bool, (b = true ↔ Path (edges e) m x y) ∧
      ∃ t, t < 2^bits v m ∧
      (step e)^[t] (call (Nat.clog 2 m) m x y,[]) = (ret b,[]) ∧
      ∀ i, i ≤ t → Fits (Nat.clog 2 m) m ((step e)^[i] (call (Nat.clog 2 m) m x y,[])) := by
  refine ⟨bounded e m x y,bounded_iff ..,?_⟩
  have q := (space e m x y).time _ (storage_injective v m)
  rw [tape_bits] at q
  exact q

theorem exponential (v m u : ℕ) (hv : v ≤ 2^u) (hm : m ≤ 2^u) :
    bits v m ≤ 6*(u+3)*(u+1) := by
  have h : 1 ≤ 2^u := pow_pos (by decide : 0 < 2) _
  have hw : v+m+4 ≤ 2^(u+3) := by rw [pow_add]; omega
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ ((Nat.clog_le_iff_le_pow (by decide)).mpr hw))
    (Nat.add_le_add_right ((Nat.clog_le_iff_le_pow (by decide)).mpr hm) _)

theorem graph (e : Graph v) (x y : Fin v) (u : ℕ) (hv : v ≤ 2^u) :
    ∃ b : Bool, (b = true ↔ Relation.ReflTransGen (edges e) x y) ∧
      ∃ t, t < 2^(6*(u+3)*(u+1)) ∧
        (step e)^[t] (call (Nat.clog 2 (v-1)) (v-1) x y,[]) = (ret b,[]) := by
  obtain ⟨b,h,t,ht,c,_⟩ := exact_resources e (v-1) x y
  rw [← finite _ (show Fintype.card (Fin v) ≤ v-1+1 by rw [Fintype.card_fin]; omega)] at h
  exact ⟨b,h,t,ht.trans_le (Nat.pow_le_pow_right (by decide) (exponential _ _ _ hv (by omega))),c⟩

end Search
end WilliamsSSE.Paper
