import Paper.EulerInitial

/-! # Clearing an arbitrary parameter one coefficient at a time -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Euler
open Williams Williams.Restriction Williams.Restriction.Stable
open Williams.Restriction.Truncation Williams.Layer
open Symbols (plus plus_mul)
open Residues Finset
variable {m n i j l : ℕ}
variable {x y z : A m}

variable {a b : Part y}

theorem Deep.mono (e : i ≤ j) (h : Deep j a) : Deep i a :=
  dvd_trans (pow_dvd_pow (T m) e) h

theorem Deep.add (v : Deep j a) (w : Deep j b) : Deep j (a+b) := by
  obtain ⟨_,p⟩ := v.first
  obtain ⟨_,q⟩ := w.first
  exact (p.add q).deep

theorem Deep.smul (v : Deep j a) (k : ℤ) : Deep j (k • a) := by
  obtain ⟨_,p⟩ := v.first
  exact (p.smul k).deep

theorem Deep.end_eq (e : m+1 ≤ j) (v : Deep j a) : a=0 := by
  obtain ⟨x,p⟩ := v
  exact Part.ext (p.trans (by rw [T,pow_eq_zero_of_le e (tau_nil _),zero_mul];rfl))

theorem degree_one (a : Part y) : Deep 1 a := by
  rw [Deep,pow_one]
  exact (aug_ideal _ _).mp a.clean

def basis (y : A m) (i : Fin m) : Part y :=
  ⟨T m^(i.val+1),by simp [ev,T,aug_zero]⟩

theorem basis_begin (y : A m) (i : Fin m) : Begins (i.val+1) (basis y i) 1 :=
  ⟨1,(mul_one _).symm,map_one _⟩

def generate (y : A m) : (Fin m → ℤ) →+ Part y where
  toFun c := ∑ i, c i • basis y i
  map_zero' := by simp
  map_add' c d := by simp [add_smul,Finset.sum_add_distrib]

theorem single (i : Fin m) (y : A m) (r : ℤ) :
    generate y (Pi.single i r)=r • basis y i := by
  change (∑ k, (Pi.single i r : Fin m → ℤ) k • basis y k) = _
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro k _ h
    rw [Pi.single_eq_of_ne h,zero_smul]
  · simp

theorem clear (i : Fin m) (h : Deep (i.val+1) a) :
    ∃ r : ℤ, Deep (i.val+1+1) (a-r • basis y i) := by
  obtain ⟨r,v⟩ := h.first
  refine ⟨r,zero_iff.mp ?_⟩
  have w := v.add ((basis_begin y i).smul r).neg
  rwa [mul_one,add_neg_cancel,← sub_eq_add_neg] at w

theorem span (k : ℕ) (e : i+k=m) (h : Deep (i+1) a) :
    ∃ c, generate y c=a := by
  induction k generalizing i a with
  | zero => exact ⟨0,(map_zero _).trans (h.end_eq (by omega)).symm⟩
  | succ k ih =>
    let j : Fin m := ⟨i,by omega⟩
    obtain ⟨r,w⟩ := clear j h
    obtain ⟨c,g⟩ := ih (i:=i+1) (by omega) w
    exact ⟨c + Pi.single j r,by rw [map_add,g,single,sub_add_cancel]⟩

theorem onto (y : A m) : Function.Surjective (generate y) :=
  fun a => span m (i:=0) (zero_add _) (degree_one a)

end WilliamsSSE.Paper.Euler
end
