import Target
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi

namespace SqLocal

variable {n : ℕ} {C : Type} {r R : ℕ}

abbrev Grid (n : ℕ) := Cell37448 n n
def close (r : ℕ) (x y : Grid n) :=
  x.1.val ≤ y.1.val+r ∧ y.1.val ≤ x.1.val+r ∧
  x.2.val ≤ y.2.val+r ∧ y.2.val ≤ x.2.val+r

def shift (x y u v : Grid n) :=
  x.1.val + v.1.val = y.1.val + u.1.val ∧
  x.2.val + v.2.val = y.2.val + u.2.val

variable {x y z u v w : Grid n}

theorem close.refl (a : Grid n) (r : ℕ) : close r a a := by unfold close; omega
theorem close.symm (a : close r x y) : close r y x := by unfold close at *; omega
theorem close.weaken (a : close r x y) (h : r ≤ R) : close R x y := by unfold close at *; omega
theorem close.plus (a : close r x y) (b : close R y z) : close (r+R) x z := by
  unfold close at *
  omega

theorem shift.symm (a : shift x y u v) : shift u v x y := by unfold shift at *; omega
theorem shift.rev (a : shift x y u v) : shift y x v u := by unfold shift at *; omega
theorem shift.comp (a : shift x y u v) (b : shift y z v w) : shift x z u w := by
  unfold shift at *
  omega
theorem shift.transfer (a : shift x y u v) (b : close r x y) : close r u v := by
  unfold close shift at *
  omega
theorem shift.unique (a : shift x x u v) : u = v := by
  unfold shift at a
  apply Prod.ext <;> apply Fin.ext <;> omega

def sees (r : ℕ) (A B : Grid n → C) (x u : Grid n) :=
  ∀ y, close r x y → ∃ v, shift x y u v ∧ A y = B v

def same (r : ℕ) (A B : Grid n → C) (x u : Grid n) :=
  sees r A B x u ∧ sees r B A u x

variable {A B : Grid n → C}

theorem same.symm (h : same r A B x u) : same r B A u x := ⟨h.2,h.1⟩

theorem same.color (h : same r A B x u) : A x = B u := by
  obtain ⟨v,d,c⟩ := h.1 x (close.refl x r)
  exact c.trans (congrArg B d.unique.symm)

theorem sees.move (h : sees R A B x u) (a : close r x y) (d : shift x y u v)
    (b : r+r ≤ R) : sees r A B y v := by
  intro z hz
  obtain ⟨w,hw,c⟩ := h z ((a.plus hz).weaken b)
  exact ⟨w,d.rev.comp hw,c⟩

theorem same.move (h : same R A B x u) (a : close r x y) (d : shift x y u v)
    (b : r+r ≤ R) : same r A B y v :=
  ⟨h.1.move a d b,h.2.move (d.transfer a) d.symm b⟩

theorem same.weaken (h : same R A B x u) (b : r ≤ R) : same r A B x u :=
  ⟨fun y hy => h.1 y (hy.weaken b),fun v hv => h.2 v (hv.weaken b)⟩

end SqLocal
