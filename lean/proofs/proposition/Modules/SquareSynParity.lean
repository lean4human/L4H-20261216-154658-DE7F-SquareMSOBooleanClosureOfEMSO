import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators

namespace Syn37448

variable {n : ℕ}

def step (x y : Fin n) := x.val + 1 = y.val

def pref (a : Fin n → ℕ) (i : Fin n) :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => j.val ≤ i.val), a j

theorem pref_first (a : Fin n → ℕ) (i : Fin n) (hi : i.val = 0) :
    pref a i = a i := by
  have e : Finset.univ.filter (fun j : Fin n => j.val ≤ i.val) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    omega
  rw [pref, e, Finset.sum_singleton]

theorem pref_next (a : Fin n → ℕ) (i j : Fin n) (h : step i j) :
    pref a j = pref a i + a j := by
  unfold step at h
  have e : Finset.univ.filter (fun k : Fin n => k.val ≤ j.val) =
      insert j (Finset.univ.filter (fun k : Fin n => k.val ≤ i.val)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    omega
  unfold pref
  rw [e, Finset.sum_insert, Nat.add_comm]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem pref_last (a : Fin n → ℕ) (i : Fin n) (h : i.val + 1 = n) :
    pref a i = ∑ j, a j := by
  have e : Finset.univ.filter (fun j : Fin n => j.val ≤ i.val) = Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  simp only [pref, e]

theorem steps {p : Fin n → Prop} (h0 : ∀ i, i.val = 0 → p i)
    (hs : ∀ i j, step i j → p i → p j) (i : Fin n) : p i := by
  by_cases hi : i.val = 0
  · exact h0 i hi
  let j : Fin n := ⟨i.val-1, by omega⟩
  exact hs j i (by simp only [step, j]; omega) (steps h0 hs j)
termination_by i.val
decreasing_by omega

def Run (f g : Fin n → Prop) : Prop :=
  (∀ i, i.val = 0 → (g i ↔ f i)) ∧
  (∀ i j, step i j → (g j ↔ (g i ↔ ¬f j)))

theorem run_iff (a : Fin n → ℕ) (f g : Fin n → Prop)
    (ha : ∀ i, f i ↔ Odd (a i)) :
    Run f g ↔ ∀ i, g i ↔ Odd (pref a i) := by
  constructor
  · rintro ⟨h0, hs⟩
    apply steps
    · intro i h
      rw [pref_first a i h, h0 i h, ha]
    · intro i j h ih
      rw [hs i j h, ih, ha, pref_next a i j h, Nat.odd_add, Nat.not_odd_iff_even]
  · intro h
    constructor
    · intro i hi
      rw [h, ha, pref_first a i hi]
    · intro i j hij
      rw [h, h, ha, pref_next a i j hij, Nat.odd_add, Nat.not_odd_iff_even]

end Syn37448
