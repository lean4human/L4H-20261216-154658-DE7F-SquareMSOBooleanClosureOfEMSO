import Mathlib.Data.Nat.Basic

namespace SqInput

theorem grow (C k : ℕ) : ∃ s : ℕ, 0 < s ∧ 4 * (4 * k * 2^(C*s) + 1)^k < 2^(s*s) := by
  let s := (4*k + C)*k + 3
  have hs : 1 ≤ s := by unfold s; omega
  refine ⟨s, hs, ?_⟩
  have h1 : 4*k + 1 ≤ 2^(4*k) := Nat.lt_two_pow_self
  have h2 : 1 ≤ 2^(C*s) := Nat.two_pow_pos _
  have h3 : 4*k * 2^(C*s) + 1 ≤ 2^((4*k + C)*s) := by
    calc
      _ ≤ 4*k * 2^(C*s) + 2^(C*s) := Nat.add_le_add_left h2 _
      _ = (4*k+1) * 2^(C*s) := (Nat.succ_mul _ _).symm
      _ ≤ 2^(4*k) * 2^(C*s) := Nat.mul_le_mul_right _ h1
      _ = 2^(4*k+C*s) := (Nat.pow_add _ _ _).symm
      _ ≤ _ := by
        apply Nat.pow_le_pow_right (by decide)
        rw [Nat.add_mul]
        exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hs) _
  calc
    _ ≤ 4 * (2^((4*k+C)*s))^k := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h3 _)
    _ = 2^(2+(4*k+C)*s*k) := by
      rw [Nat.pow_add, Nat.pow_mul 2 ((4*k+C)*s) k]
    _ < 2^(s*s) := by
      apply Nat.pow_lt_pow_right (by decide)
      rw [Nat.mul_right_comm (4*k+C) s k]
      have he : s*s = (4*k+C)*k*s + 3*s := Nat.add_mul _ _ _
      rw [he]
      omega

end SqInput
