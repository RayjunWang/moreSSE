import Paper.SourceSecurity

/-! # Lossless input layouts and uniform output projections -/
set_option autoImplicit false
noncomputable section
namespace SSEID.Hill
open Game Binding Circuit Rates Finset
open scoped Classical
variable {X Y Z J : Type} {m n k d a b c : ℕ} {S : Code X}
open Codec
variable {t : ℕ} {U : Code Y} {V : Code Z}

theorem Bus.decode_layout {e : Y ≃ Vec n} {u : X → Vec n}
    (l : Layout U e) (p : Bus S c u) : Out S c U (fun x => e.symm (u x)) := by
  intro w hw
  rcases l.2 w hw with ⟨b,rfl⟩ | ⟨i,rfl⟩
  · exact (Builds.const b).bound (Nat.zero_le _)
  simp only [Function.comp_def,Equiv.apply_symm_apply]
  exact p i

theorem Out.through {e : Y ≃ Vec n} {u : X → Y} {v : Y → Z}
    (l : Layout U e) (p : Out S 0 U u) (q : Out U c V v) :
    Out S c V (fun x => v (u x)) := by
  intro w hw
  have k := p.call l (q w hw)
  rw [Nat.mul_zero,zero_add] at k
  exact k

def cut (h : m ≤ n) : Vec n ≃ Vec m × Vec (n-m) :=
  (castWidth (Codec.join (Equiv.refl _) (Equiv.refl _)) (Nat.add_sub_of_le h)).symm

theorem cut_layout (h : m ≤ n) :
    Layout (duo (coord m) (coord (n-m))) (cut h).symm :=
  ((Layout.refl _).prod (Layout.refl _)).cast _

def proj (h : m ≤ n) (x : Vec n) := (cut h x).1

theorem proj_cost (h : m ≤ n) {u : X → Vec n} (p : Bus S c u) :
    Bus S c (fun x => proj h (u x)) :=
  ((p.decode_layout (cut_layout h)).left).bus

theorem proj_uniform (h : m ≤ n) (T : Vec m → ℚ) :
    avg (fun x => T (proj h x)) = avg T := by
  unfold proj
  rw [avg_equiv (cut h) _ (fun z => T z.1) (fun _ => rfl),avg_pair]
  simp only [avg_const]

variable (f : Vec n → Vec n)
def start (h : seedLen f ≤ t) : Vec t ≃ Seed f × Vec (t-seedLen f) :=
  (castWidth (Codec.join (singleLayout f) (Equiv.refl _)) (Nat.add_sub_of_le h)).symm

theorem start_layout (h : seedLen f ≤ t) :
    Layout (duo (seedCode f) (coord (t-seedLen f))) (start f h).symm :=
  ((source_layout f).prod (Layout.refl _)).cast _

theorem finish_size (h : seedLen f ≤ t) : t+1 ≤ publicLen f + (t-seedLen f) := by
  have := stretch f
  omega

def finish (h : seedLen f ≤ t) (z : Public f × Vec (t-seedLen f)) : Vec (t+1) :=
  proj (finish_size f h) (Codec.join (publicLayout f) (Equiv.refl _) z)

theorem finish_uniform (h : seedLen f ≤ t) (T : Vec (t+1) → ℚ) :
    avg (fun z => T (finish f h z)) = avg T := by
  let e := Codec.join (publicLayout f) (Equiv.refl (Vec (t-seedLen f)))
  exact (avg_equiv e _ (fun x => T (proj (finish_size f h) x)) (fun _ => rfl)).trans
    (proj_uniform _ _)

theorem finish_cost (h : seedLen f ≤ t) {u : X → Public f × Vec (t-seedLen f)}
    (p : Out S c (duo (publicCode f) (coord (t-seedLen f))) u) :
    Bus S c (fun x => finish f h (u x)) :=
  proj_cost _ (p.encode ((public_layout f).prod (Layout.refl _)))

def extend (h : seedLen f ≤ t) (x : Vec t) : Vec (t+1) :=
  let p := start f h x
  finish f h (generate f p.1,p.2)

end SSEID.Hill
end
