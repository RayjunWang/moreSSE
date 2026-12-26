import Paper.WordCircuit

/-!
# Gate counts for expansion and prefix fixing

If one expansion takes c gates, then r expansions take at most rc
gates. Prefixes are fixed advice. Reordering coordinates and retaining
the first bit do not introduce extra gates.
-/
set_option autoImplicit false
noncomputable section
namespace SSEID.Circuit
open Rates Binding Codec Protocol Stretch
open scoped Classical
variable {X : Type} {t q r c : ℕ}
variable {g : Vec t → Vec (t+1)}

theorem cons_layout (m : ℕ) : Layout (duo (coord 1) (coord m)) (cons m) :=
  ((Layout.refl 1).prod (Layout.refl m)).cast (Nat.add_comm ..)

theorem uncons_first (t : ℕ) :
    Builds (coord (t+1)) (read (fun z => ((cons t).symm z).1) (coord 1)) 0 := by
  refine ⟨_,_,.start,le_rfl,?_⟩
  intro _ h
  obtain ⟨w,hw,rfl⟩ := h
  exact (cons_layout t).reverse ⟨_,.inl ⟨_,hw,rfl⟩,rfl⟩

theorem uncons_second (t : ℕ) :
    Builds (coord (t+1)) (read (fun z => ((cons t).symm z).2) (coord t)) 0 := by
  refine ⟨_,_,.start,le_rfl,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  exact (cons_layout t).reverse ⟨_,.inr ⟨_,hw,rfl⟩,rfl⟩

theorem Builds.prepend {S : Code X} {a : X → Vec 1} {b : X → Vec q}
    (ha : Builds S (read a (coord 1)) 0) (hb : Builds S (read b (coord q)) c) :
    Builds S (read (fun x => cons q (a x,b x)) (coord (q+1))) c := by
  have hh := ha.pair hb
  rw [zero_add] at hh
  apply hh.out
  rintro _ ⟨w,hw,rfl⟩
  have he := (cons_layout q).forward (show (w ∘ cons q) ∈ read (cons q) (coord (q+1))
    from ⟨_,hw,rfl⟩)
  rcases he with ⟨y,hy,he⟩|⟨y,hy,he⟩
  · exact .inl ⟨y,hy,funext fun x => congrFun he (a x,b x)⟩
  · exact .inr ⟨y,hy,funext fun x => congrFun he (a x,b x)⟩

theorem Builds.fixed {S : Code X} {Y : Type} (a : Y) (T : Code Y) :
    Builds S (read (fun _ => a) T) 0 := by
  refine ⟨_,_,.start,le_rfl,?_⟩
  rintro _ ⟨w,_,rfl⟩
  exact .inr ⟨w a,rfl⟩

theorem next_cost (h : Builds (coord t) (read (expand g r) (coord (t+r))) c) :
    Builds (coord (t+1)) (read (nextBlock g r) (coord (t+(r+1)))) c := by
  have a := (uncons_second t).seq (h.pull (fun z => ((cons t).symm z).2))
  rw [zero_add,read_comp] at a
  exact (uncons_first t).prepend a

theorem expansion_cost (hg : Builds (coord t) (read g (coord (t+1))) c) (r : ℕ) :
    Builds (coord t) (read (expand g r) (coord (t+r))) (r*c) := by
  induction r with
  | zero =>
    rw [zero_mul]
    exact Builds.given (read_id _).subset
  | succ r ih =>
    have he := hg.seq ((next_cost ih).pull g)
    rw [read_comp,add_comm c (r*c),← Nat.succ_mul] at he
    exact he

theorem focus_cost (hg : Builds (coord t) (read g (coord (t+1))) c)
    {T : Vec (t+r) → ℚ} {U : Vec (t+1) → ℚ} (h : Focus g r T U) :
    ∃ (e : Bool) (f : Vec (t+1) → Vec (t+r)),
      Builds (coord (t+1)) (read f (coord (t+r))) (r*c) ∧
      ∀ z, U z = if e then T (f z) else 0 := by
  induction h with
  | empty T => exact ⟨false,fun _ => 0,(Builds.fixed _ _).bound (Nat.zero_le _),fun _ => rfl⟩
  | here r T =>
    exact ⟨true,_,(next_cost (expansion_cost hg r)).bound
      (Nat.mul_le_mul_right _ (Nat.le_succ _)), fun _ => rfl⟩
  | later r T U b _ ih =>
    obtain ⟨e,f,hf,he⟩ := ih
    exact ⟨e,_,((Builds.fixed b _).prepend hf).bound
      (Nat.mul_le_mul_right _ (Nat.le_succ _)),he⟩

def OneSize (p : ℕ → Params) (g : ∀ n, BitGen (p n)) :=
  Gets (Circuit.seed p) (raw (fun n => (p n).tau+1)) g

theorem rearrange_layout (p : Params) :
    Layout (coord (p.tau+extra p)) (rearrange p) :=
  (Layout.refl _).cast (Stretch.length _)

theorem OneSize.stretch {p : ℕ → Params} {g : ∀ n, BitGen (p n)}
    (h : OneSize p g) (hp : Scale p) :
    GenSize p (fun n => generator (p n) (g n)) := by
  obtain ⟨c,hc,hh⟩ := h
  have he : Poly (fun n => extra (p n)) := hp.k.of_bound fun _ => Nat.sub_le _ _
  refine ⟨_,he.mul hc,fun n => ?_⟩
  have k := expansion_cost (g:=g n) (hh n) (extra (p n))
  apply k.out
  rintro _ ⟨w,hw,rfl⟩
  exact ⟨_,(rearrange_layout (p n)).forward ⟨w,hw,rfl⟩,rfl⟩

end SSEID.Circuit
end
