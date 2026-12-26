import Paper.CollectDigits

/-! # Uniform construction of the word of a given digit list -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation
open Primrec

variable {α : Type} [Primcodable α]

theorem geo_prim : Primrec₂ geo := by
  have z : Primrec fun p : Terms × ℕ => geo p.1 p.2 := by
    refine (Primrec.nat_rec' (f := fun z : Terms × ℕ => z.2)
      (h := fun z c => plus (power 0) (times z.1 c.2)) snd (Primrec.const nilTerms)
      (plus_prim.comp (Primrec.const (power 0))
        (times_prim.comp (fst.comp fst) (snd.comp snd))).to₂).of_eq ?_
    intro x
    induction x.2 with
    | zero => rfl
    | succ n ih => exact congrArg (fun v => plus (power 0) (times x.1 v)) ih
  exact z.to₂

theorem reflected_prim : Primrec₂ reflected := by
  have a : Primrec fun p : Terms × Terms => letter 0 1 p.1 :=
    letter_prim (Primrec.const 0) (Primrec.const 1) fst
  have b : Primrec fun p : Terms × Terms => letter 1 0 (minus p.2) :=
    letter_prim (Primrec.const 1) (Primrec.const 0) (minus_prim.comp snd)
  exact (list_append.comp (list_append.comp a b) a).to₂

theorem torus_prim : Primrec₂ torus :=
  (list_append.comp (reflected_prim.comp fst snd)
    (Primrec.const (reflected (minus (power 0)) (minus (power 0))))).to₂

theorem symbol_prim {a b r : α → Terms} (ha : Primrec a) (hb : Primrec b) (hr : Primrec r) :
    Primrec fun x => symbol (a x) (b x) (r x) := by
  have u := letter_prim (Primrec.const 1) (Primrec.const 0)
    (minus_prim.comp (times_prim.comp hb hr))
  have v := letter_prim (Primrec.const 0) (Primrec.const 1) (minus_prim.comp ha)
  have w := letter_prim (Primrec.const 1) (Primrec.const 0) hb
  have y := letter_prim (Primrec.const 0) (Primrec.const 1) (times_prim.comp ha hr)
  have z := torus_prim.comp
    (plus_prim.comp (Primrec.const (power 0)) (minus_prim.comp (times_prim.comp ha hb))) hr
  exact list_append.comp (list_append.comp (list_append.comp (list_append.comp u v) w) y)
    (star_prim.comp z)

theorem slot_prim : Primrec₂ slot := by
  have a : Primrec fun x : ℕ × ℕ => power x.2 := power_prim.comp snd
  have b : Primrec fun _ : ℕ × ℕ => power 1 := Primrec.const _
  exact (Primrec.ite (Primrec.eq.comp snd (Primrec.const 0)) (Primrec.const [])
    (symbol_prim a b (geo_prim.comp (times_prim.comp b a) fst))).to₂

theorem number_prim : Primrec₂ number := by
  have a : Primrec fun p : List ℕ × ℕ => p.1.getD p.2 0 := (list_getD 0).comp fst snd
  exact (Primrec.ite (nat_le.comp a snd) a (Primrec.const 0)).to₂

theorem normalize_prim : Primrec₂ normalize :=
  (list_map (g := fun (p : ℕ × List ℕ) => number p.2) (list_range.comp fst)
    (number_prim.comp (snd.comp fst) snd).to₂).to₂

theorem copies_prim : Primrec₂ copies := by
  have z : Primrec fun p : Script × ℕ => copies p.1 p.2 := by
    refine (Primrec.nat_rec' (f := fun z : Script × ℕ => z.2)
      (h := fun z c => c.2 ++ z.1) snd (Primrec.const ([] : Script))
      (list_append.comp (snd.comp snd) (fst.comp fst)).to₂).of_eq ?_
    intro x
    induction x.2 with
    | zero => rfl
    | succ n ih => exact congrArg (fun v => v ++ x.1) ih
  exact z.to₂

theorem rep_prim : Primrec₂ representative :=
  (list_flatMap (g := fun (p : ℕ × List ℕ) i => copies (slot p.1 i) (number p.2 i))
    (list_range.comp fst)
    (copies_prim.comp (slot_prim.comp (fst.comp fst) snd)
      (number_prim.comp (snd.comp fst) snd)).to₂).to₂

end WilliamsSSE.Paper.CentralWord
end
