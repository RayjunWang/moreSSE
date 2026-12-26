import Paper.EnrollmentCircuit

/-!
# Padding, change of length and the circuit one-way function
-/
set_option autoImplicit false
noncomputable section
namespace SSEID
open Rates Filter Binding Codec

theorem Rates.Poly.comp {f a : ℕ → ℕ} (hf : Poly f) (ha : Poly a)
    (ht : ∀ n, n ≤ a n) : Poly fun n => f (a n) := by
  obtain ⟨k,hk⟩ := hf
  obtain ⟨j,hj⟩ := ha.pow k
  obtain ⟨m,hm⟩ := eventually_atTop.1 hk
  refine ⟨j,?_⟩
  filter_upwards [eventually_ge_atTop m,hj] with n hn h
  exact (hm _ (hn.trans (ht n))).trans h

namespace Circuit
open scoped Classical
variable {A B : ℕ → Type} {S : Ports A} {Q : Ports B}

theorem Gets.reindex {a : ℕ → ℕ} (ha : Poly a) (ht : ∀ n, n ≤ a n)
    {u : ∀ n, A n → B n} (h : Gets S Q u) :
    Gets (fun n => S (a n)) (fun n => Q (a n)) (fun n => u (a n)) := by
  obtain ⟨c,hc,hh⟩ := h
  exact ⟨_,hc.comp ha ht,fun n => hh (a n)⟩

variable {p : ℕ → Params} {a : ℕ → ℕ}

theorem Gets.prefix (ha : ∀ n, (p n).threshold ≤ a n) {u : ∀ n, A n → Vec (a n)}
    (h : Gets S (raw a) u) :
    Gets S (keyBits p) (fun n x => (Endpoint.splitCoins (p n) (a n) (ha n) (u n x)).1) := by
  let Q := pair (keyBits p) (raw (fun n => a n - (p n).m))
  have he (n : ℕ) : Layout (Q n) (Endpoint.splitCoins (p n) (a n) (ha n)).symm := by
    apply Layout.cast
    exact (key_layout p n).prod (Layout.refl _)
  exact (h.deserialize he).fst

theorem Gets.padKey (ha : ∀ n, (p n).threshold ≤ a n) {u : ∀ n, A n → Key (p n)}
    (h : Gets S (pairBits p) u) :
    Gets S (raw a) (fun n x => Endpoint.pad (p n) (a n) (ha n) (u n x)) := by
  let d := fun n => a n - (p n).endpointBits
  have he (n : ℕ) : (p n).endpointBits + d n = a n := by
    have h := ha n
    unfold Params.threshold at h
    unfold d
    omega
  have k := h.paired (fixed (Q:=raw d) (fun _ => 0))
  exact k.serialize fun n => ((endpoints_layout p n).prod (Layout.refl (d n))).cast (he n)

theorem atLength_circuit (hp : Scale p) (ha : ∀ n, (p n).threshold ≤ a n) :
    Gets (raw a) (raw a) (fun n => Endpoint.atLength (p n) (a n) (ha n)) :=
  (((Gets.input (raw a)).prefix ha).enrolled hp).padKey ha

def LengthPreservingSize (f : ∀ n, Vec n → Vec n) :=
  Gets (raw id) (raw id) f

private theorem copy_length {a n c : ℕ} (he : a = n)
    (h : Builds (coord a) (read (Endpoint.family a) (coord a)) c) :
    Builds (coord n) (read (Endpoint.family n) (coord n)) c := by subst a; exact h

theorem padded_size : LengthPreservingSize Endpoint.family := by
  let a := fun n => max (level 0).threshold n
  have ha (n) : (level 0).threshold ≤ a n := le_max_left _ _
  have hp : Scale (fun n => Endpoint.parameter (a n)) := by
    refine ⟨1,?_⟩
    filter_upwards [eventually_ge_atTop (level 0).threshold] with n hn
    rw [pow_one]
    exact ((Endpoint.param_le _).trans (Endpoint.fits (ha n))).trans_eq (max_eq_right hn)
  have k := atLength_circuit hp (a:=a) (fun n => Endpoint.fits (ha n))
  obtain ⟨c,hc,h⟩ := k
  refine ⟨_,hc,fun n => ?_⟩
  change Builds (coord n) (read (Endpoint.family n) (coord n)) (c n)
  by_cases he : (level 0).threshold ≤ n
  · apply copy_length (a:=a n) (max_eq_right he)
    unfold Endpoint.family
    simp only [dif_pos (ha n)]
    exact h n
  · unfold Endpoint.family
    simp only [dif_neg he]
    exact (Builds.given (read_id _).subset).bound (Nat.zero_le _)

def OneWay (f : ∀ n, Vec n → Vec n) : Prop :=
  LengthPreservingSize f ∧
  ∀ w : ℕ → ℕ, Poly w →
    ∀ I : ∀ n, Vec n → Vec (w n) → Vec n,
      Gets (pair (raw id) (raw w)) (raw id) (fun n u => I n u.1 u.2) →
      Negligible (fun n => ((Game.avg fun x => Game.avg fun t =>
        Game.hit (f n (I n (f n x) t) = f n x)) : ℝ))

theorem HardSSE.oneWay (H : HardSSE) : OneWay Endpoint.family := by
  refine ⟨padded_size,fun w hw I hI => ?_⟩
  apply Endpoint.inversion_negligible I
  intro a ha hpoly
  have hb (n : ℕ) : (level n).threshold ≤ a n := (Finset.mem_Ico.mp (ha n)).1
  have ht (n : ℕ) : n ≤ a n :=
    (Nat.le_succ n).trans ((Endpoint.param_le (level n)).trans (hb n))
  let z := fun n (k : Key (level n)) t =>
    I (a n) (Endpoint.pad (level n) (a n) (hb n) k) t
  let F := fun n k t => Endpoint.convert (level n) (a n) (hb n) (z n k t)
  have hf (n : ℕ) (k : Key (level n)) (t : Vec (w (a n))) : validWidth (level n) (F n k t) :=
    (Protocol.key_statement (level n) (Endpoint.splitCoins (level n) (a n) (hb n)
      (z n k t)).1).2.1
  have hi := Gets.input (pair (pairBits level) (raw (fun n => w (a n))))
  have hz := (hI.reindex hpoly ht).comp ((hi.fst.padKey hb).paired hi.snd)
  exact H _ (hw.comp hpoly ht) F hf ((hz.prefix hb).witnessBits levels)

end Circuit
end SSEID
end
