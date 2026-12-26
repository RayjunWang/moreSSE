import Paper.ComparisonSelf

/-! # A cycle with a choice of c colours on each link -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Dilation
open Williams Williams.StationaryTriangles Matrix Patterns Signed Orders Periods
open scoped Fin.CommRing Fin.NatCast
variable {m n d N k j c : ℕ} [NeZero m] [NeZero d]
open Bridge Williams.PositiveDelay Polynomial
variable {M : Type} [AddCommGroup M] [Module Z M] {g : Fin m → M} {x : M}
  {f : Fin 2 → M}

def graph (c m : ℕ) [NeZero m] : Mat m m :=
  Matrix.of fun i j => if i+1=j then c else 0
def y (c : ℕ) : Z := (X:Z) * (c:Z)
abbrev base (c j : ℕ) := Rotation.F (y c) ((y c)^j)

theorem at_one (p : Model (base c j) f) : f 1 = 0 := by
  simpa [Marks.cols,Marks.ev,Matrix.col,base,Rotation.F,Fin.sum_univ_two] using congrFun p.kills 1

theorem returns (p : Model (base c j) f) : (1-y c * y c^j) • f 0 = 0 := by
  simpa [Marks.cols,Marks.ev,Matrix.col,base,Rotation.F,Fin.sum_univ_two] using congrFun p.kills 0

variable (c) in
abbrev system (m : ℕ) [NeZero m] := Bridge.turn (ints (graph c m))
def phaseList (c m : ℕ) (x : M) (i : Fin m) := (y c)^i.val • x

theorem successor (g : Fin m → M) (i : Fin m) :
    Marks.cols g (cm (ints (graph c m))) (i+1) = (c:Z) • g i := by
  rw [Marks.cols,Marks.ev,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [Matrix.col,cm,ints,graph]
  intro j _ e
  simp [Matrix.col,cm,ints,graph,e]

theorem relation (g : Fin m → M) : Marks.cols g (system c m) = 0 ↔
    ∀ i : Fin m, (y c) • g i = g (i+1) := by
  rw [system,turn_iff]
  constructor
  · intro e i
    simpa only [Pi.smul_apply,successor,← mul_smul,y] using congrFun e (i+1)
  intro e
  funext i
  obtain ⟨i,rfl⟩ := (Equiv.addRight (1:Fin m)).surjective i
  change (X:Z) • Marks.cols g _ (i+1) = g (i+1)
  rw [successor,← mul_smul,← e];rfl

theorem power_time (h : Model (system c m) g) (n : ℕ) :
    (y c)^n • g 0 = g (n:Fin m) := by
  induction n with
  | zero => simp
  | succ n t => rw [pow_succ',mul_smul,t,(relation (c:=c) _).mp h.kills,Nat.cast_succ]

theorem periodic (h : Model (system c m) g) : (y c)^m • g 0 = g 0 := by
  rw [power_time h,Fin.natCast_self]

theorem phases (e : (y c)^m • x = x) :
    Marks.cols (phaseList c m x) (system c m) = 0 := by
  rw [relation]
  intro i
  rw [phaseList,phaseList,← mul_smul,← pow_succ']
  have v : i+1 = ((i.val+1 : ℕ) : Fin m) := by simp
  rw [v,Fin.val_natCast]
  by_cases t : i.val+1 = m
  · rw [t,Nat.mod_self,pow_zero,one_smul,e]
  rw [Nat.mod_eq_of_lt (by omega)]

theorem scalar_time (h : Model (base c j) f) : (y c)^(j+1) • f 0 = f 0 := by
  have a := returns h
  rw [sub_smul,one_smul,sub_eq_zero,← pow_succ'] at a
  exact a.symm

theorem collapse {g : Fin (j+1) → M} (h : Model (system c (j+1)) g) :
    Marks.cols ![g 0,0] (base c j) = 0 := by
  funext i
  fin_cases i <;> simp [Marks.cols,Marks.ev,Matrix.col,base,Rotation.F,
    Fin.sum_univ_two,sub_smul,← pow_succ',periodic h]

theorem model (h : Model (base c j) f) :
    Model (system c (j+1)) (phaseList c (j+1) (f 0)) := by
  refine model_of_inverse ?_ (phases (scalar_time h)) ?_
  · intro z
    obtain ⟨u,rfl⟩ := h.spans z
    exact ⟨Pi.single 0 (u 0),by
      simp [Marks.ev,Pi.single_apply,ite_smul,phaseList,Fin.sum_univ_two,at_one h]⟩
  let D := system c (j+1)
  have a := canonical D
  obtain ⟨φ,e⟩ := h.map (collapse a)
  refine ⟨φ,fun l => ?_⟩
  rw [phaseList,map_smul,e]
  change (y c)^l.val • generators D 0 = _
  rw [power_time a,Fin.cast_val_eq_self]
end WilliamsSSE.Paper.Dilation
end
