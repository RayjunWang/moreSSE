import Paper.BlockCircuit

/-!
# From one-bit pseudorandomness to tests on the protocol pads
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol Game Stretch
open scoped Classical

variable {A R : ℕ → Type}
def Testable (S : Ports A) (T : ∀ n, A n → ℚ) :=
  ∃ w : ℕ → ℕ, Poly w ∧ ∃ F : ∀ n, A n → Vec (w n) → Bool,
    Cheap (Circuit.pair S (raw w)) (fun n u => F n u.1 u.2) ∧
    ∀ n x, avg (fun t => hit (F n x t = true)) = T n x

theorem Testable.tape [∀ n, Fintype (R n)] {S : Ports A} {Q : Ports R}
    (hq : Fair Q) (f : ∀ n, A n → R n → Bool)
    (hf : Cheap (Circuit.pair S Q) (fun n u => f n u.1 u.2))
    {T : ∀ n, A n → ℚ} (h : ∀ n x, avg (fun t => hit (f n x t = true)) = T n x) :
    Testable S T := by
  obtain ⟨w,hw,e⟩ := hq
  choose e he using e
  refine ⟨w,hw,fun n a u => f n a ((e n).symm u),?_,?_⟩
  · have k := Gets.input (Circuit.pair S (raw w))
    have a := k.fst.paired (k.snd.deserialize he)
    exact (hf.get.comp a).probe (b:=fun _ => id) (fun _ => rfl)
  · intro n x
    rw [← h n x]
    exact avg_equiv (e n).symm _ _ (fun _ => rfl)

theorem Testable.pre {B : ℕ → Type} {S : Ports A} {Q : Ports B}
    {T : ∀ n, A n → ℚ} (h : Testable S T)
    {f : ∀ n, B n → A n} (hf : Gets Q S f) (e : ℕ → Bool) :
    Testable Q (fun n x => if e n then T n (f n x) else 0) := by
  obtain ⟨w,hw,F,hf',hF⟩ := h
  refine ⟨w,hw,fun n x u => e n && F n (f n x) u,?_,?_⟩
  · have a := Gets.input (Circuit.pair Q (raw w))
    have k := (hf.comp a.fst).paired a.snd
    exact Cheap.gate (· && ·) (Cheap.const e)
      ((hf'.get.comp k).probe (b:=fun _ => id) (fun _ => rfl))
  · intro n x
    dsimp only
    cases e n
    · simp [hit,avg_value]
    · simpa using hF n (f n x)

def oneOutput (p : ℕ → Params) := raw (fun n => (p n).tau + 1)

/-- Pseudorandomness against ordinary randomized Boolean circuits. -/
def Secure (g : ∀ n, BitGen (level n)) :=
  ∀ U : ∀ n, Single (level n), Testable (oneOutput level) U →
    Negligible (fun n => (advantage (g n) (U n) : ℝ))

theorem Testable.focus {p : ℕ → Params} {g : ∀ n, BitGen (p n)}
    {T : ∀ n, Pad (p n) → ℚ} {U : ∀ n, Single (p n)}
    (h : Testable (pad p) T) (hp : Scale p) (hg : OneSize p g)
    (hu : ∀ n, Focus (g n) (extra (p n)) (T n ∘ rearrange (p n)) (U n)) :
    Testable (oneOutput p) U := by
  obtain ⟨c,hc,k⟩ := hg
  choose e f hf he using fun n => focus_cost (g:=g n) (k n) (hu n)
  have hb : Poly (fun n => extra (p n)) := hp.k.of_bound fun _ => Nat.sub_le _ _
  have hf' : Gets (oneOutput p) (raw (fun n => (p n).tau + extra (p n))) f :=
    ⟨_,hb.mul hc,hf⟩
  have hr := hf'.serialize (fun n => rearrange_layout (p n))
  have heq : U = (fun n x => if e n then T n (rearrange (p n) (f n x)) else 0) :=
    funext fun n => funext fun x => he n x
  rw [heq]
  exact h.pre hr e

theorem Secure.pad_security {g : ∀ n, BitGen (level n)}
    (hs : Secure g) (hg : OneSize level g)
    {T : ∀ n, Pad (level n) → ℚ} (ht : Testable (pad level) T)
    (hb : ∀ n, test (T n)) :
    Negligible (fun n => (advantage (generator (level n) (g n)) (T n) : ℝ)) := by
  choose U hu _ h using fun n => pad_gap _ (g n) (T n) (hb n)
  exact loss g (U:=U) (fun n => ⟨abs_nonneg _,h n⟩) (hs _ (ht.focus levels hg hu))

end SSEID.Circuit
end
