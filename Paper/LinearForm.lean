import Paper.LinearSpan

/-! # Affine functions on additive monoids -/
set_option autoImplicit false
namespace WilliamsSSE.Paper.LinearSets
open Finset
variable {I J K : Type} {M N : Type} [AddCommMonoid M] [AddCommMonoid N]


structure Form (M N : Type) [AddCommMonoid M] [AddCommMonoid N] where
  base : N
  dir : M →+ N

namespace Form

variable {P : Type} [AddCommMonoid P] (f g : Form M N)

def eval (x : M) := f.base + f.dir x

def constant (z : N) : Form M N := ⟨z,0⟩

theorem eval_constant (z : N) (x : M) : (constant z).eval x = z := by
  simp [constant,eval]

def plus : Form M N := ⟨f.base + g.base,f.dir + g.dir⟩

theorem eval_plus (x : M) : (f.plus g).eval x = f.eval x + g.eval x := by
  simp only [plus,eval,AddMonoidHom.add_apply]
  ac_rfl

def post (a : N →+ P) : Form M P := ⟨a f.base,a.comp f.dir⟩

theorem eval_post (a : N →+ P) (x : M) : (f.post a).eval x = a (f.eval x) := by
  simp [eval,post]

def together (g : Form M P) : Form M (N × P) :=
  ⟨(f.base,g.base),f.dir.prod g.dir⟩

theorem eval_together (g : Form M P) (x : M) :
    (f.together g).eval x = (f.eval x,g.eval x) := rfl

def project (a : N → P) (z : a 0 = 0) (b : ∀ x y, a (x+y) = a x + a y) :
    Form M P := f.post ⟨⟨a,z⟩,b⟩

theorem eval_project (a : N → P) (z : a 0 = 0) (b : ∀ x y, a (x+y) = a x + a y)
    (x : M) : (f.project a z b).eval x = a (f.eval x) := f.eval_post _ _

def family [DecidableEq N] (b : Family M) : Family N :=
  (f.eval b.1,b.2.image f.dir)

def push [DecidableEq N] (t : ListOf M) : ListOf N := t.image f.family

theorem push_iff [DecidableEq N] {z : N} (t : ListOf M) :
    Member (f.push t) z ↔ ∃ y, Member t y ∧ f.eval y = z := by
  constructor
  · rintro ⟨b,p,v,q,rfl⟩
    obtain ⟨b,w,rfl⟩ := mem_image.mp p
    obtain ⟨y,h,rfl⟩ := Span.lift (s:=b.2) f.dir q
    exact ⟨b.1+y,⟨b,w,y,h,rfl⟩,by simp [eval,family,add_assoc]⟩
  · rintro ⟨y,⟨b,w,u,h,rfl⟩,rfl⟩
    exact ⟨_,mem_image_of_mem f.family w,_,h.image f.dir,by simp [eval,family,add_assoc]⟩
end Form

end WilliamsSSE.Paper.LinearSets
