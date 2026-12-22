import SquareGlue
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

namespace SqLocal
open scoped Classical

theorem note_bound (C : Type) [Fintype C] (R : ℕ) :
    ∃ k : ℕ, ∀ s : ℕ, Fintype.card (Note C R s) ≤ 2^(k*s) := by
  let a := Fintype.card (Option C)
  let b := Fintype.card (Index C R)
  refine ⟨4 * a * R + 4 * b, ?_⟩
  intro s
  have card : Fintype.card (Note C R s) =
      a^((R+R)*(s+s)) * ((s+s)*(s+s)+1)^b := by
    simp only [Note, EdgeKey, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, a, b]
  rw [card]
  have h : (s+s)*(s+s)+1 ≤ 2^(4*s) := by
    calc
      _ ≤ (s+s+1)*(s+s+1) := by
        rw [show (s+s+1)*(s+s+1) = (s+s)*(s+s)+1+4*s by ring]
        omega
      _ ≤ 2^(s+s)*2^(s+s) :=
        Nat.mul_le_mul (Nat.lt_two_pow_self) (Nat.lt_two_pow_self)
      _ = _ := by rw [← pow_add]; congr 1; omega
  calc
    _ ≤ (2^a)^((R+R)*(s+s)) * (2^(4*s))^b :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_of_lt Nat.lt_two_pow_self) _)
        (Nat.pow_le_pow_left h _)
    _ = _ := by rw [← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring

end SqLocal
