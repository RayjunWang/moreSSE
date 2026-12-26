import Paper.PerronApproxRoot

/-! # A single determinant for the normalized left Perron row -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.PerronTest
open Matrix Finset _root_.WilliamsSSE.Paper.Oscillation Perron
open _root_.WilliamsSSE.Paper.Orbit
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {A : Matrix I I ℕ} {x y w : I → ℝ} {r : ℝ} {i : I}
  {a b h t q k m n d e : ℕ}
  {D : ℕ} {u : ℤ} {y' : I → ℤ}

def sample (A : Matrix I I ℕ) (u : ℤ) (h : ℕ) : Matrix I I ℤ :=
  of fun i j => (if i = j then u else 0) - (A j i:ℤ)*h + h

theorem approx_entry (g : Approx (line x) h D r u 1 D) (v : ∀ i j, A i j ≤ m) (i j : I) :
    Approx (line x) h D (system (realM A) r i j) (sample A u h i j) 1 (D+m+1) := by
  have e : Approx (line x) h D (r * (1 : Matrix I I ℝ) i j : ℝ)
      (if i = j then u else 0) 1 D := by
    by_cases f : i = j
    · subst j
      simpa using g
    simpa [f,Matrix.one_apply] using Approx.zero (line x) D 1 D g.pos
  have t := Approx.integer (line x) D 1 (A j i) g.pos (m:=m) (by simpa using v j i)
  simpa only [system,Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    transpose_apply,of_apply,Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_one,
    sample,realM,Matrix.map_apply,Nat.coe_castRingHom,Complex.ofReal_natCast,
    Int.cast_natCast,pow_one] using (e.sub t).add (Approx.one (line x) D 1 g.pos)

def coHeight (d D m : ℕ) := detCost (d+2) d (D+m+1)

theorem approx_det (g : Approx (line x) h D r u 1 D) (v : ∀ i j, A i j ≤ m) :
    Approx (line x) h D (system (realM A) r).det (sample A u h).det
      (Fintype.card I) (coHeight (Fintype.card I) D m) := by
  change Approx _ _ _ (Complex.ofRealHom (system (realM A) r).det) _ _ _
  rw [RingHom.map_det]
  simpa only [one_mul,coHeight] using Approx.det g.pos (Z:=Complex.ofRealHom.mapMatrix
    (system (realM A) r)) (U:=sample A u h) (approx_entry g v)

theorem approx_cofactor (p : Normal A r w x i) (g : Approx (line x) h D r u 1 D)
    (v : ∀ i j, A i j ≤ m) (j : I) :
    Approx (line x) h D ((system (realM A) r).det * w j : ℝ)
      ((sample A u h).updateCol j (fun _ => h)).det (Fintype.card I)
        (coHeight (Fintype.card I) D m) := by
  rw [system_cramer p.weight]
  let M := (system (realM A) r).updateCol j (fun _ => 1)
  change Approx _ _ _ (Complex.ofRealHom M.det) _ _ _
  rw [RingHom.map_det]
  have f (l s : I) : Approx (line x) h D (Complex.ofRealHom.mapMatrix M l s)
      (((sample A u h).updateCol j (fun _ => h)) l s) 1 (D+m+1) := by
    change Approx _ _ _ ((M l s:ℝ):ℂ) _ _ _
    unfold M
    by_cases b : s = j
    · subst s
      rw [updateCol_self,updateCol_self,Complex.ofReal_one]
      simpa only [pow_one] using (Approx.one (line x) D 1 g.pos).up (show 1 ≤ D+m+1 by omega)
    rw [updateCol_ne b,updateCol_ne b]
    exact approx_entry g v _ _
  simpa only [one_mul,coHeight] using Approx.det g.pos f

end WilliamsSSE.Paper.PerronTest
end
