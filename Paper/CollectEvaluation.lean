import Paper.CollectAction

/-! # Evaluating the projection by row updates on finite lists -/
set_option autoImplicit false
noncomputable section
namespace WilliamsSSE.Paper.CentralWord
open Williams Williams.Restriction Williams.Restriction.Stable Williams.Restriction.Truncation

abbrev ArrayCode := List Terms

def get (v : ArrayCode) (i : ℕ) := v.getD i nilTerms

def row (t : Token) (v : ArrayCode) :=
  if t.1 = t.2.1 then v else
    v.set t.1 (plus (times t.2.2 (get v t.2.1)) (get v t.1))

def action (w : Script) (v : ArrayCode) := w.foldr row v

variable {N b i j k : ℕ} {w : Script} {v : ArrayCode} {u : Vec (RingAt N)}

theorem get_set (p : i < v.length) (a : Terms) :
    get (v.set j a) i = if j = i then a else get v i := by
  rw [get, get, List.getD_eq_getElem _ _ (by simpa using p : i < (v.set j a).length),
      List.getElem_set, List.getD_eq_getElem _ _ p]

theorem row_length (t : Token) (v : ArrayCode) : (row t v).length = v.length := by
  unfold row
  split <;> simp

theorem action_length (w : Script) (v : ArrayCode) : (action w v).length = v.length := by
  induction w with
  | nil => rfl
  | cons t w ih =>
    change (row t (action w v)).length = _
    rw [row_length,ih]

theorem evaluate (h : extent w ≤ v.length) (hv : ∀ i < v.length, value N (get v i) = u i)
    (hi : i < v.length) : value N (get (action w v) i) = image N w u i := by
  induction w generalizing i with
  | nil =>
    simp only [action,List.foldr_nil,image,run,map_one,Equiv.Perm.one_apply]
    exact hv i hi
  | cons t w ih =>
    obtain ⟨r,c,a⟩ := t
    obtain ⟨hr,hc,hw⟩ := sized h
    change value N (get (if r = c then action w v else
      (action w v).set r (plus (times a (get (action w v) c)) (get (action w v) r))) i) = _
    by_cases e : r = c
    · subst c
      rw [if_pos rfl,skip,ih hw hi]
    rw [if_neg e,get_set (by rw [action_length]; exact hi)]
    by_cases m : r = i
    · subst i
      rw [if_pos rfl,plus_value,times_value,change_row e,ih hw hc,ih hw hr]
    rw [if_neg m,unchanged e m,ih hw hi]

def initialVec (b k : ℕ) : ArrayCode :=
  (List.range b).map fun i => if i = k then power 0 else nilTerms

theorem initial_length (b k : ℕ) : (initialVec b k).length = b := by
  simp [initialVec]

theorem initial_value (N : ℕ) (hi : i < (initialVec b k).length) :
    value N (get (initialVec b k) i) = single k (1:RingAt N) i := by
  rw [get,List.getD_eq_getElem _ _ hi]
  unfold initialVec at hi ⊢
  rw [List.getElem_map,List.getElem_range]
  by_cases e : i = k
  · rw [if_pos e,power_value,pow_zero,single,if_pos e]
  rw [if_neg e,nil_value,single,if_neg e]

def central (N : ℕ) (w : Script) : Prop :=
  ∀ k < extent w, ∀ i < extent w, same N
    (get (action w (initialVec (extent w) k)) i) (get (initialVec (extent w) k) i)

theorem central_iff (N : ℕ) (w : Script) : central N w ↔ project (run N w) = 1 := by
  rw [fixes_iff]
  unfold central
  refine forall_congr' fun k => forall_congr' fun _ =>
    forall_congr' fun i => forall_congr' fun hi => ?_
  have hw : extent w ≤ (initialVec (extent w) k).length := by rw [initial_length]
  have e : i < (initialVec (extent w) k).length := lt_of_lt_of_le hi hw
  rw [← value_eq,evaluate hw (fun _ h => initial_value N h) e,initial_value N e]

end WilliamsSSE.Paper.CentralWord
end
