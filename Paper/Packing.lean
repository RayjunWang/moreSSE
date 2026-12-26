import Paper.Stack

/-!
# Bit storage of the reachability machine

Six integers per record suffice, including the tag. The stack has
at most D records, and the current task uses one more.
-/
set_option autoImplicit false
namespace WilliamsSSE.Paper.Search
open _root_.WilliamsSSE.Paper.Search.Task

variable {v w D m k : ℕ}

abbrev Row (α : Type) := α × α × α × α × α × α

def rawTask : Task v → Row ℕ
  | call d n x y => (0,d,n,x,y,0)
  | loop d n x y i => (1,d,n,x,y,i)
  | ret true => (2,0,0,0,0,0)
  | ret false => (3,0,0,0,0,0)

def rawSlot : Option (Frame v) → Row ℕ
  | none => (0,0,0,0,0,0)
  | some ⟨d,n,x,y,z,true⟩ => (1,d,n,x,y,z)
  | some ⟨d,n,x,y,z,false⟩ => (2,d,n,x,y,z)

theorem task_injective : Function.Injective (rawTask (v:=v)) := by
  rintro (_|_|(_|_)) (_|_|(_|_)) <;>
    simp [rawTask,Fin.val_inj]

theorem slot_injective : Function.Injective (rawSlot (v:=v)) := by
  rintro (_|⟨a,b,c,d,e,(_|_)⟩) (_|⟨f,g,h,i,j,(_|_)⟩) <;>
    simp [rawSlot,Fin.val_inj]

def Small (w : ℕ) (a : Row ℕ) : Prop :=
  a.1 < w ∧ a.2.1 < w ∧ a.2.2.1 < w ∧ a.2.2.2.1 < w ∧ a.2.2.2.2.1 < w ∧ a.2.2.2.2.2 < w

def raw (D : ℕ) (s : State v) (i : Fin (D+1)) : Row ℕ :=
  if i.val = 0 then rawTask s.1 else rawSlot s.2[i.val-1]?

theorem raw_inj {a b : State v} (h : Fits D m a) (g : Fits D m b) (e : raw D a = raw D b) :
    a = b := by
  apply Prod.ext
  · apply task_injective
    simpa only [raw,Fin.val_zero,if_true] using congrFun e 0
  apply List.ext_getElem?
  intro i
  by_cases hi : i<D
  · apply slot_injective
    simpa [raw] using congrFun e ⟨i+1,by omega⟩
  rw [List.getElem?_eq_none (h.1.trans (le_of_not_gt hi)),
    List.getElem?_eq_none (g.1.trans (le_of_not_gt hi))]

theorem small (hw : 3 < w) (hv : v < w) (hd : D < w) (hm : m < w)
    {a : State v} (h : Fits D m a) (i : Fin (D+1)) : Small w (raw D a i) := by
  obtain ⟨q,s⟩ := a
  obtain ⟨_,g,t⟩ := h
  simp only at g t
  rw [raw]
  split
  · cases q with
    | call d n x y => simp only [Small,rawTask] at *; omega
    | loop d n x y j => simp only [Small,rawTask] at *; omega
    | ret b => cases b <;> simp only [Small,rawTask] <;> omega
  · dsimp only
    by_cases hi : i.val-1 < s.length
    · rw [List.getElem?_eq_getElem hi]
      have u := g s[i.val-1] (List.getElem_mem hi)
      generalize s[i.val-1] = f at *
      rcases f with ⟨a,b,x,y,z,_|_⟩ <;> simp only [Small,rawSlot] at * <;> omega
    rw [List.getElem?_eq_none (by omega)]
    simp only [rawSlot,Small]
    omega

def pack (k : ℕ) (a : Row ℕ) : Row (Fin (2^k)) :=
  (Fin.ofNat _ a.1,Fin.ofNat _ a.2.1,Fin.ofNat _ a.2.2.1,Fin.ofNat _ a.2.2.2.1,
    Fin.ofNat _ a.2.2.2.2.1,Fin.ofNat _ a.2.2.2.2.2)

def unpack (a : Row (Fin (2^k))) : Row ℕ :=
  (a.1,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2.1,a.2.2.2.2.2)

theorem unpack_pack {a : Row ℕ} (h : Small (2^k) a) : unpack (pack k a) = a := by
  rcases h with ⟨a₁,a₂,a₃,a₄,a₅,a₆⟩
  simp only [unpack,pack,Fin.val_ofNat,Nat.mod_eq_of_lt a₁,Nat.mod_eq_of_lt a₂,
    Nat.mod_eq_of_lt a₃,Nat.mod_eq_of_lt a₄,Nat.mod_eq_of_lt a₅,Nat.mod_eq_of_lt a₆]

abbrev Tape (D k : ℕ) := Fin (D+1) → Row (Fin (2^k))

def storage (D k : ℕ) (s : State v) : Tape D k := fun i => pack k (raw D s i)

theorem restore (hw : 3 < 2^k) (hv : v < 2^k) (hd : D < 2^k) (hm : m < 2^k)
    {a b : State v} (h : Fits D m a) (g : Fits D m b) (e : storage D k a = storage D k b) :
    a = b := by
  apply raw_inj h g
  funext i
  exact (unpack_pack (small hw hv hd hm h i)).symm.trans
    ((congrArg unpack (congrFun e i)).trans (unpack_pack (small hw hv hd hm g i)))

theorem tape_bits (D k : ℕ) : Fintype.card (Tape D k) = 2 ^ (6*k*(D+1)) := by
  simp only [Tape,Row,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin]
  rw [pow_mul]
  congr 1
  simp only [← pow_add]
  congr 1
  omega

def wordSize (v m : ℕ) := Nat.clog 2 (v+m+4)

theorem wordSize_spec (v m : ℕ) :
    3 < 2^wordSize v m ∧ v < 2^wordSize v m ∧ Nat.clog 2 m < 2^wordSize v m ∧
      m < 2^wordSize v m := by
  have h : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have g := (Nat.clog_le_iff_le_pow (by decide : 1<2)).mpr h
  have r : v+m+4 ≤ 2^wordSize v m := Nat.le_pow_clog (by decide) _
  omega

/-- A fixed-width recording of every configuration in the verified run. -/
theorem storage_injective (v m : ℕ) :
    Set.InjOn (storage (Nat.clog 2 m) (wordSize v m)) {s : State v | Fits (Nat.clog 2 m) m s} := by
  obtain ⟨hw,hv,hd,hm⟩ := wordSize_spec v m
  exact fun _ h _ g e => restore hw hv hd hm h g e

end WilliamsSSE.Paper.Search
