import Paper.TorusBlocks
import Paper.TriangleReward

/-! # Reading inversion charges in the actual cyclic coordinates -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Sorting
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open TriangleSymbol
variable {R M : Type} [CommRing R] [AddCommMonoid M]

open Layers Residues
variable {N : ℕ} (h : 0 < N)

def symbol (u v : (RingAt N)ˣ) : SG.Vector N :=
  -digit h (u:RingAt N) ((1-(v:RingAt N))*↑u⁻¹)

theorem encoded (u v : (RingAt N)ˣ) (g : aug h (v:RingAt N)=1) :
    (encode h (symbol h u v)).val=brace u v :=
  Residues.read (by simp [Permitted,g]) (by rw [to_factor,vr])

def reading (z : ℕ → (RingAt N)ˣ) (p : ∀ a, aug h (z a:RingAt N)=1) :
    Reading (RingAt N) (SG.Vector N) where
  scale := z
  pair a b := symbol h (z a) (z b)
  out v := (encode h v).val
  empty := by rw [encode_zero];rfl
  combine a b := by rw [encode_add];rfl
  central a := kernel_central (encode h a).property.1
  matchesPair a b := encoded h (z a) (z b) (p b)

def zeta (a : ℕ) : (RingAt N)ˣ :=
  if e : 0 < a then seriesUnit (1-tau N^a) (h:=h)
    (by simp [aug_zero,zero_pow e.ne']) else 1

theorem zeta_val {a : ℕ} (p : 0 < a) : (zeta h a:RingAt N)=1-tau N^a := by
  rw [zeta,dif_pos p]
  rfl

theorem zeta_aug (a : ℕ) : aug h (zeta h a:RingAt N)=1 := by
  by_cases w : 0 < a
  · simp [zeta_val h w,aug_zero,zero_pow w.ne']
  rw [zeta,dif_neg w,Units.val_one,map_one]

def torus := reading h (zeta h) (zeta_aug h)

theorem endpoint (k : ℕ) (w : List (List Slot))
    (e : ∀ t ∈ w, rangeOK (Finset.Icc 1 N) t ∧ t.Pairwise byLength)
    (kn : k ∉ w.flatten.map Prod.fst) (nd : (w.flatten.map Prod.fst).Nodup) :
    (torus h).word k w.flatten =
      (encode h (vertexCost (Finset.Icc 1 N) (fun a b => symbol h (zeta h a) (zeta h b)) w)).val *
        (torus h).word k (w.flatten.insertionSort byLength) :=
  formula (torus h) k e kn nd

end WilliamsSSE.Paper.Sorting
end
