import Mathlib.Data.Finset.Card

namespace SquareRect

/-- Exactly the relation P is covered by at most M combinatorial rectangles. -/
def Cover {α : Type*} (M : ℕ) (P : α → α → Prop) : Prop :=
  ∃ R : Finset (Finset α × Finset α), R.card ≤ M ∧
    ∀ x y, P x y ↔ ∃ r ∈ R, x ∈ r.1 ∧ y ∈ r.2

end SquareRect
