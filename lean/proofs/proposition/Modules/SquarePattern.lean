import SquareMove
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sets

namespace SqLocal

variable {n : ℕ} {C : Type} {r R : ℕ}
abbrev Side (r : ℕ) := Fin (r+r+1)
abbrev Pat (C : Type) (r : ℕ) := Set (Side r × Side r × C)

def pat (r : ℕ) (A : Grid n → C) (x : Grid n) : Pat C r :=
  {p | ∃ y : Grid n, y.1.val + r = x.1.val + p.1.val ∧
    y.2.val + r = x.2.val + p.2.1.val ∧ A y = p.2.2}

variable {x u : Grid n} {A B : Grid n → C}

theorem pat_subset (h : sees r A B x u) : pat r A x ⊆ pat r B u := by
  rintro p ⟨y,a,b,c⟩
  have h₁ := p.1.isLt
  have h₂ := p.2.1.isLt
  obtain ⟨v,d,e⟩ := h y (by unfold close; omega)
  unfold shift at d
  exact ⟨v,by omega,by omega,e.symm.trans c⟩

theorem sees_of_subset (h : pat r A x ⊆ pat r B u) : sees r A B x u := by
  intro y a
  unfold close at a
  let i : Side r := ⟨y.1.val + r - x.1.val,by omega⟩
  let j : Side r := ⟨y.2.val + r - x.2.val,by omega⟩
  have e : y.1.val+r = x.1.val+i.val := by dsimp [i]; omega
  have f : y.2.val+r = x.2.val+j.val := by dsimp [j]; omega
  have p : (i,j,A y) ∈ pat r A x := ⟨y,e,f,rfl⟩
  obtain ⟨v,d,g,c⟩ := h p
  change v.1.val+r = u.1.val+i.val at d
  change v.2.val+r = u.2.val+j.val at g
  exact ⟨v,by unfold shift; omega,c.symm⟩

theorem same_iff : same r A B x u ↔ pat r A x = pat r B u :=
  ⟨fun h => Set.Subset.antisymm (pat_subset h.1) (pat_subset h.2),
   fun h => ⟨sees_of_subset h.le,sees_of_subset h.ge⟩⟩

abbrev Index (C : Type) (R : ℕ) := Σ r : Fin (R+1), Pat C r.val

open scoped Classical

noncomputable def centers (r : ℕ) (A : Grid n → C) (p : Pat C r) : Finset (Grid n) :=
  Finset.univ.filter (fun x => pat r A x = p)

theorem mem_centers {p : Pat C r} : x ∈ centers r A p ↔ pat r A x = p := by
  simp only [centers, Finset.mem_filter, Finset.mem_univ, true_and]

def balanced (R : ℕ) (A B : Grid n → C) :=
  ∀ r ≤ R, ∀ p : Pat C r, (centers r A p).card = (centers r B p).card

theorem balanced.symm (h : balanced R A B) : balanced R B A :=
  fun r hr p => (h r hr p).symm

theorem balanced.weaken (h : balanced R A B) (a : r ≤ R) : balanced r A B :=
  fun j hj => h j (Nat.le_trans hj a)

end SqLocal
