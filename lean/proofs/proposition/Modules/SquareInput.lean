import Target
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

namespace SqInput

abbrev Bits (s : ℕ) := Finset (Fin s × Fin s)

private def place {s : ℕ} : (Fin s × Fin s) ↪ Cell37448 (s+s) (s+s) where
  toFun z := (⟨z.1.val, by omega⟩, ⟨s + z.2.val, by omega⟩)
  inj' := by
    intro u v h
    apply Prod.ext <;> apply Fin.ext
    · exact congrArg (fun z => z.1.val) h
    · exact Nat.add_left_cancel (congrArg (fun z => z.2.val) h)

private theorem region {s : ℕ} (x : Bits s) {z : Cell37448 (s+s) (s+s)}
    (h : z ∈ x.map place) : z.1.val < s ∧ s ≤ z.2.val := by
  obtain ⟨p, _, rfl⟩ := Finset.mem_map.mp h
  exact ⟨p.1.isLt, Nat.le_add_right _ _⟩

noncomputable def pic {s : ℕ} (x y : Bits s) : Image37448 (s+s) (s+s) 4 :=
  fun z => if z ∈ x.map place then 1 else if z.swap ∈ y.map place then 2 else 0

theorem top {s : ℕ} (x y y' : Bits s) (z : Cell37448 (s+s) (s+s))
    (hz : z.1.val < s) : pic x y z = pic x y' z := by
  have h (w : Bits s) : z.swap ∉ w.map place := fun e => Nat.not_le_of_lt hz (region w e).2
  simp only [pic, ite_eq_right (h y), ite_eq_right (h y')]

theorem bot {s : ℕ} (x x' y : Bits s) (z : Cell37448 (s+s) (s+s))
    (hz : s ≤ z.1.val) : pic x y z = pic x' y z := by
  have h (w : Bits s) : z ∉ w.map place := fun e => Nat.not_lt_of_ge hz (region w e).1
  simp only [pic, ite_eq_right (h x), ite_eq_right (h x')]

theorem correct {s : ℕ} (x y : Bits s) :
    (Finset.univ.filter (fun z : Cell37448 (s+s) (s+s) =>
      pic x y z = 1 ∧ pic x y z.swap = 2)).card = (x ∩ y).card := by
  rw [← Finset.card_map (f := place) (s := x ∩ y), Finset.map_inter]
  apply congrArg Finset.card
  ext z
  rw [Finset.mem_filter, and_iff_right (Finset.mem_univ z)]
  have h₁ : pic x y z = 1 ↔ z ∈ x.map place := by
    unfold pic
    split
    · simp_all
    · split <;> simp_all
  rw [h₁, Finset.mem_inter]
  apply and_congr_right
  intro h
  have hz : z.swap ∉ x.map place :=
    fun e => Nat.not_lt_of_ge (region x h).2 (region x e).1
  simp only [pic, ite_eq_right hz, Prod.swap_swap]
  split <;> simp_all

end SqInput
