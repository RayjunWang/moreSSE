import Paper.SignedLag
import Paper.OrderAut

/-!
# Sign-gyration on signed stationary isomorphisms

For a word in forward orientation the column map acts by the product
of the forward rectangles, with the inverse orientation on dimension
groups. The level is subtracted in the vector, so the result is
independent of all delays, already before passing to the quotient.
-/

set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.Stationary
open Williams Williams.PositiveDelay Williams.StationaryTriangles
open WilliamsSSE.Signed (Mat Chain)
open Matrix
variable {m n r a b N : ℕ} {A : Mat m m} {B : Mat n n} {C : Mat r r}
  {X : ZMat m n} {Y : ZMat n r} {F : D B →ₗ[ℤ] D A} {G : D C →ₗ[ℤ] D B}
  {u v : SG.Vector N}

def timeValue (A : Mat m m) (N : ℕ) : SG.Vector N :=
  (SG.rule N).cost (ints A) (ints (1 : Mat m m))

theorem time_step (A : Mat m m) (N : ℕ) :
    Chain (SG.rule N) (ints A) (ints A) (ints A) (timeValue A N) := by
  apply Chain.step
  · rw [← ints_mul,Matrix.mul_one]
  · rw [← ints_mul,Matrix.one_mul]

theorem time_power (A : Mat m m) (N k : ℕ) :
    Chain (SG.rule N) (ints A) (ints A) (ints A^k) (k • timeValue A N) := by
  induction k with
  | zero => rw [pow_zero,zero_smul]; exact .nil _
  | succ k ih => rw [pow_succ,succ_nsmul]; exact ih.join (time_step _ _)

theorem time_allowed (A : Mat m m) (N : ℕ) : timeValue A N ∈ SG.group A N := by
  have hr : Components.Realizes A A A :=
    ⟨0,by rw [pow_zero,Matrix.one_mul]; simpa using Action.Word.delay A 1⟩
  exact SG.necessary hr ⟨0,by rw [pow_zero,Matrix.one_mul]; exact time_step A N⟩

theorem chain_comm {M : ZMat m m} {L : ZMat n n}
    (w : Chain (SG.rule N) M L X u) : M*X = X*L := by
  induction w with
  | nil => simp
  | cons P Q _ ih =>
    rw [Matrix.mul_assoc,← Matrix.mul_assoc Q P,ih,Matrix.mul_assoc]

theorem time_equal (w : Chain (SG.rule N) (ints A) (ints B) X u) :
    timeValue A N = timeValue B N := by
  have h := (time_step A N).join w
  rw [chain_comm w] at h
  have e := WilliamsSSE.Signed.unique h (w.join (time_step B N))
  rw [add_comm u] at e
  exact add_right_cancel e

def VectorOf (N : ℕ) (F : D B →ₗ[ℤ] D A) (v : SG.Vector N) : Prop :=
  ∃ (X : ZMat m n) (a : ℕ) (u : SG.Vector N), Describes F X a ∧
    Chain (SG.rule N) (ints A) (ints B) X u ∧ v = u - a • timeValue A N

theorem vector_unique (h : VectorOf N F u) (g : VectorOf N F v) : u = v := by
  obtain ⟨U,c,p,hU,hp,rfl⟩ := h
  obtain ⟨V,d,q,hV,hq,rfl⟩ := g
  obtain ⟨i,j,he,hm⟩ := (hU.eq_iff hV).mp rfl
  have hi := (time_power A N i).join hp
  rw [hm] at hi
  have hw := WilliamsSSE.Signed.unique hi ((time_power A N j).join hq)
  have ht := congrArg (fun k : ℕ => k • timeValue A N) he
  simp only [add_smul] at ht
  calc
    _ = (i • timeValue A N + p) - (c • timeValue A N + i • timeValue A N) := by abel
    _ = _ := by rw [hw,ht]; abel

theorem vector_add (h : VectorOf N F u) (g : VectorOf N G v) :
    VectorOf N (F.comp G) (u+v) := by
  obtain ⟨X,c,p,hX,hp,rfl⟩ := h
  obtain ⟨Y,d,q,hY,hq,rfl⟩ := g
  refine ⟨_,_,_,hX.comp hY,hp.join hq,?_⟩
  rw [time_equal hp,add_smul]
  abel

variable {e : D B ≃ₗ[ℤ] D A} {f : D C ≃ₗ[ℤ] D B}

theorem StationaryIso.single_vector (h : StationaryIso e) (N : ℕ) :
    ∃! u, VectorOf N e.toLinearMap u := by
  obtain ⟨X,a,u,hx,w⟩ := h.word (SG.rule N)
  have hs : VectorOf N e.toLinearMap (u-a • timeValue A N) := ⟨X,a,u,hx,w,rfl⟩
  exact ⟨_,hs,fun _ hv => vector_unique hv hs⟩

def vector (N : ℕ) (h : StationaryIso e) : SG.Vector N := (h.single_vector N).choose

theorem vector_spec (N : ℕ) (h : StationaryIso e) : VectorOf N e.toLinearMap (vector N h) :=
  (h.single_vector N).choose_spec.1

theorem StationaryIso.join (h : StationaryIso e) (g : StationaryIso f) :
    StationaryIso (f.trans e) := fun z => by
  exact (congrArg e (g z)).trans (h (f z))

theorem vector_comp (N : ℕ) (h : StationaryIso e) (g : StationaryIso f) :
    vector N (h.join g) = vector N h + vector N g :=
  vector_unique (vector_spec N _) (vector_add (vector_spec N h) (vector_spec N g))

theorem equiv_stationary (x : Actions A B) : StationaryIso (equiv x) := linear_time x

theorem vector_class (N : ℕ) (x : Actions A B) :
    (QuotientAddGroup.mk (vector N (equiv_stationary x)) : Values A N) = value N x := by
  obtain ⟨s,rfl⟩ := cases_action x
  let c := chosen N s
  obtain ⟨d,w⟩ := chosen_spec N s
  rw [ints_mul,ints_pow] at w
  have hm : Describes (equiv (action s)).toLinearMap (ints s.U) s.a := s.models
  have hv : VectorOf N (equiv (action s)).toLinearMap
      (c - (s.a+d) • timeValue A N) := ⟨_,_,_,hm.raise d,w,rfl⟩
  rw [vector_unique (vector_spec N (equiv_stationary (action s))) hv,QuotientAddGroup.mk_sub]
  have hz := (QuotientAddGroup.eq_zero_iff _).mpr
    ((SG.group A N).nsmul_mem (time_allowed A N) (s.a+d))
  rw [hz,sub_zero]
  rfl

theorem signed_criterion (ha : Components.PrimitiveGraph A) (hb : Components.PrimitiveGraph B)
    (t : SG.Tail A N) (h : Ordered e) :
    WordAction e ↔ vector N (e:=e) h.1 ∈ SG.group A N := by
  obtain ⟨x,rfl,_⟩ := (corresponds e).mp h
  rw [action_realized,realized_iff ha hb t,← QuotientAddGroup.eq_zero_iff,vector_class]

end WilliamsSSE.Paper.Stationary
end
