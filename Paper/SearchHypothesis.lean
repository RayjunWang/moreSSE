import Paper.FinalCircuit

/-!
# The exact circuit hypothesis on sampled endpoints

The quantified circuit receives the two fixed-width matrices and an
independent uniform binary tape. Its success event accepts every valid
bounded word, including words other than the one used by enrollment.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol Game
open scoped Classical

abbrev Key (p : Params) := BMat p × BMat p
abbrev Word (p : Params) := Factors p.d p.h

def validWidth (p : Params) (z : Word p) := ∀ m s i j, z m s i j < 2^p.b

def issued (p : Params) {R : Type} [Fintype R] (f : Key p → R → Word p) : ℚ :=
  avg (fun r : Enrollment.Seed p => avg (fun t =>
    hit (statement p (Adversary.publicKey p r) (f (Endpoint.pair p r) t))))

def wordBits (p : ℕ → Params) := factors p (fun n => (p n).b)

def HardSSE : Prop :=
  ∀ w : ℕ → ℕ, Poly w →
    ∀ F : ∀ n, Key (level n) → Vec (w n) → Word (level n),
    (∀ n k t, validWidth (level n) (F n k t)) →
    Gets (Circuit.pair (pairBits level) (raw w)) (wordBits level)
      (fun n x => F n x.1 x.2) →
    Negligible (fun n => (issued (level n) (F n) : ℝ))

theorem unpack_fmt (p : Params) (k : Key p) :
    format p (Endpoint.unpack p k) :=
  ⟨fun _ _ => Fin.isLt _,fun _ _ => Fin.isLt _⟩

variable {A R : ℕ → Type} {S : Ports A} {p : ℕ → Params}

theorem Gets.unpack (hp : Scale p) {f : ∀ n, A n → Key (p n)}
    (h : Gets S (pairBits p) f) :
    Gets S (pub p) (fun n x => Endpoint.unpack (p n) (f n x)) := by
  apply paired
  · apply gridOf hp.d
    exact fun i j => via_iff.mp ((h.fst.item i).item j)
  · apply gridOf hp.d
    exact fun i j => via_iff.mp ((h.snd.item i).item j)

def normalize (p : Params) (y : Answer p) : Word p :=
  fun m s i j => (y.getD 0) m s i j % 2^p.b

theorem normalize_width (p : Params) (y : Answer p) : validWidth p (normalize p y) :=
  fun _ _ _ _ => Nat.mod_lt _ (by positivity)

theorem normalize_ok {p : Params} {P : Public p} {y : Answer p} (h : output P y) :
    statement p P (normalize p y) := by
  obtain ⟨z,rfl,hz⟩ := h
  have he : normalize p (some z) = z := by
    funext m s i j
    exact Nat.mod_eq_of_lt (hz.2.1 m s i j)
  rwa [he]

theorem Gets.normalizeWord (hp : Scale p) {f : ∀ n, A n → Answer (p n)}
    (h : Gets S (opt (wordBits p)) f) :
    Gets S (wordBits p) (fun n x => normalize (p n) (f n x)) := by
  have hd := h.defaulted (hp.narrow_factors hp.b) (fun _ => 0)
  apply array (poly_fin (hp.h.add (poly_const 1)))
  intro m
  apply array (poly_const (Fintype.card Bool))
  intro s
  apply gridOf hp.d
  intro i j
  apply via_iff.mpr
  apply (((hd.item m).item s).entryAt i j).toBV.congr
  intro n x
  unfold normalize
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_mod]

theorem HardSSE.fair [∀ n, Fintype (R n)] (H : HardSSE)
    {U : Ports R} (hu : Fair U)
    (F : ∀ n, Key (level n) → R n → Word (level n))
    (hw : ∀ n k t, validWidth (level n) (F n k t))
    (hF : Gets (Circuit.pair (pairBits level) U) (wordBits level)
      (fun n x => F n x.1 x.2)) :
    Negligible (fun n => (issued (level n) (F n) : ℝ)) := by
  obtain ⟨w,hw',he⟩ := hu
  choose e h using he
  let J := fun n k t => F n k ((e n).symm t)
  have hi := Gets.input (Circuit.pair (pairBits level) (raw w))
  have ne := H w hw' J (fun n k u => hw n k ((e n).symm u)) (hF.comp (hi.fst.paired (hi.snd.deserialize h)))
  have heq (n : ℕ) : issued (level n) (F n) = issued (level n) (J n) := by
    apply avg_congr
    intro r
    exact (avg_equiv (e n).symm _ _ fun _ => rfl).symm
  simp only [heq]
  exact ne

theorem HardSSE.answers [∀ n, Fintype (R n)] (H : HardSSE)
    {U : Ports R} (hu : Fair U)
    (f : ∀ n, Public (level n) → R n → Answer (level n))
    (hf : Gets (Circuit.pair (pairBits level) U) (opt (wordBits level))
      (fun n x => f n (Endpoint.unpack (level n) x.1) x.2)) :
    Negligible (fun n => (Adversary.publicSuccess (level n) (f n) : ℝ)) := by
  let F := fun n k t => normalize (level n) (f n (Endpoint.unpack (level n) k) t)
  have h := H.fair hu F (fun _ _ _ => normalize_width _ _) (hf.normalizeWord levels)
  apply h.of_le
  · exact fun _ => Rat.cast_nonneg.mpr (avg_nonneg fun _ => avg_nonneg fun _ => (hit_bounds _).1)
  apply Filter.Eventually.of_forall
  intro n
  apply Rat.cast_le.mpr
  apply avg_le
  intro r
  apply avg_le
  intro t
  by_cases he : output (Adversary.publicKey (level n) r)
      (f n (Adversary.publicKey (level n) r) t)
  · exact (hit_bounds _).2.trans_eq (hit_pos (normalize_ok he)).symm
  · exact (hit_neg he).trans_le (hit_bounds _).1

end SSEID.Circuit
end
