import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SquareRect

open Finset

variable {ι : Type*} [DecidableEq ι]

def entry (x y : Finset ι) : ℤ :=
  if (x ∩ y).card % 2 = 1 then -1 else 1

private def flipAt (i : ι) (x : Finset ι) : Finset ι :=
  if i ∈ x then x.erase i else insert i x

private theorem flip_ne (i : ι) (x : Finset ι) : flipAt i x ≠ x := by
  intro h
  have hn : i ∈ flipAt i x ↔ i ∉ x := by
    by_cases hi : i ∈ x <;> simp [flipAt, hi]
  rw [h] at hn
  exact iff_not_self hn

private theorem flip_twice (i : ι) (x : Finset ι) : flipAt i (flipAt i x) = x := by
  by_cases hi : i ∈ x
  · simp [flipAt, hi, insert_erase hi]
  · simp [flipAt, hi]

private theorem flip_sign (i : ι) (x y z : Finset ι) (hy : i ∈ y) (hz : i ∉ z) :
    entry x y * entry x z + entry (flipAt i x) y * entry (flipAt i x) z = 0 := by
  have step (s : Finset ι) (hi : i ∉ s) :
      entry s y * entry s z + entry (insert i s) y * entry (insert i s) z = 0 := by
    have hn : i ∉ s ∩ y := fun h => hi (mem_inter.mp h).1
    unfold entry
    rw [insert_inter_of_mem hy, card_insert_of_notMem hn, insert_inter_of_notMem hz]
    split_ifs <;> omega
  by_cases hi : i ∈ x
  · rw [add_comm]
    simpa [flipAt, hi, insert_erase hi] using step (x.erase i) (notMem_erase i x)
  · simpa [flipAt, hi] using step x hi

variable [Fintype ι]

private theorem vanish (y z : Finset ι) (h : ¬ y ⊆ z) :
    ∑ x, entry x y * entry x z = 0 := by
  obtain ⟨i, hy, hz⟩ := not_subset.mp h
  exact sum_ninvolution (flipAt i) (fun x => flip_sign i x y z hy hz)
    (fun x _ => flip_ne i x) (fun _ => mem_univ _) (flip_twice i)

theorem orthogonal (y z : Finset ι) : ∑ x, entry x y * entry x z =
    if y = z then (Fintype.card (Finset ι) : ℤ) else 0 := by
  split
  · next h =>
      subst z
      have he (x : Finset ι) : entry x y * entry x y = 1 := by
        unfold entry
        split <;> simp
      simp [he]
  · next h =>
      by_cases h' : y ⊆ z
      · simpa only [mul_comm] using vanish z y (fun h'' => h (Subset.antisymm h' h''))
      · exact vanish y z h'

private theorem energy (B : Finset (Finset ι)) :
    ∑ x, (∑ y ∈ B, entry x y) ^ 2 =
      (B.card : ℤ) * Fintype.card (Finset ι) := by
  simp only [sq, sum_mul, mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ _y ∈ B, (Fintype.card (Finset ι) : ℤ) := by
      apply sum_congr rfl
      intro y hy
      rw [sum_comm]
      simp [orthogonal, hy]
    _ = _ := by simp

theorem hadamard (A B : Finset (Finset ι)) :
    (∑ p ∈ A ×ˢ B, entry p.1 p.2) ^ 2 ≤
      ((A ×ˢ B).card : ℤ) * Fintype.card (Finset ι) := by
  rw [sum_product, card_product, Nat.cast_mul, mul_assoc, ← energy]
  apply (sq_sum_le_card_mul_sum_sq (s := A) (f := fun x => ∑ y ∈ B, entry x y)).trans
  exact mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _))
    (Int.natCast_nonneg _)


end SquareRect
