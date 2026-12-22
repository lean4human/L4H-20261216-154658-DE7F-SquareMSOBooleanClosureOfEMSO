import SquareRectDef
import SquareRectHadamard
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SquareRect

open Finset

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

private theorem bias (A B : Finset (Finset ι)) (E : Finset (Finset ι × Finset ι))
    (hE : E ⊆ A ×ˢ B) (hsize : 4 * E.card < (A ×ˢ B).card)
    (hconst : ∀ p ∈ (A ×ˢ B) \ E, ∀ q ∈ (A ×ˢ B) \ E,
      Odd (p.1 ∩ p.2).card ↔ Odd (q.1 ∩ q.2).card) :
    (A ×ˢ B).card ≤ 4 * Fintype.card (Finset ι) := by
  let R := A ×ˢ B
  let f : Finset ι × Finset ι → ℤ := fun p => entry p.1 p.2
  have hcard := card_sdiff_add_card_eq_card hE
  have hpos : 0 < (R \ E).card := by
    unfold R
    omega
  obtain ⟨q, hq⟩ := card_pos.mp hpos
  have heq : ∑ p ∈ R \ E, f p = ((R \ E).card : ℤ) * f q := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_congr rfl
    intro p hp
    have h := hconst p hp q hq
    simp only [Nat.odd_iff] at h
    simp only [f, entry, h]
  have hlo : -(E.card : ℤ) ≤ ∑ p ∈ E, f p := by
    calc
      _ = ∑ _p ∈ E, (-1 : ℤ) := by simp
      _ ≤ _ := sum_le_sum fun p _ => by unfold f entry; split <;> omega
  have hhi : ∑ p ∈ E, f p ≤ (E.card : ℤ) := by
    calc
      _ ≤ ∑ _p ∈ E, (1 : ℤ) := sum_le_sum fun p _ => by unfold f entry; split <;> omega
      _ = _ := by simp
  have diff : (R.card : ℤ) ≤ 2 * (∑ p ∈ R, f p) ∨
      (R.card : ℤ) ≤ -2 * (∑ p ∈ R, f p) := by
    have hsum : ∑ p ∈ R \ E, f p + ∑ p ∈ E, f p = ∑ p ∈ R, f p :=
      sum_sdiff hE
    have hqv : f q = 1 ∨ f q = -1 := by unfold f entry; split <;> simp
    change (R \ E).card + E.card = R.card at hcard
    change 4 * E.card < R.card at hsize
    rcases hqv with h | h <;> rw [h] at heq <;> omega
  have hs : (∑ p ∈ R, f p) ^ 2 ≤ (R.card : ℤ) * Fintype.card (Finset ι) :=
    hadamard A B
  have hn : (0 : ℤ) < R.card := by
    change 4 * E.card < R.card at hsize
    omega
  have hsq : (R.card : ℤ)^2 ≤ 4 * (∑ p ∈ R, f p)^2 := by
    rcases diff with h | h
    · nlinarith only [sq_le_sq' (by linarith : -(2 * (∑ p ∈ R, f p)) ≤ (R.card : ℤ)) h]
    · nlinarith only [sq_le_sq' (by linarith : -(-2 * (∑ p ∈ R, f p)) ≤ (R.card : ℤ)) h]
  have hb : (R.card : ℤ) ≤ 4 * Fintype.card (Finset ι) := by
    apply le_of_mul_le_mul_left _ hn
    nlinarith only [hsq, hs]
  change R.card ≤ _
  omega

/-- A Boolean combination of bounded rectangle covers computing intersection parity
requires many rectangles or many predicates. -/
theorem lower_bound {M : ℕ} (P : κ → Finset ι → Finset ι → Prop)
    (hc : ∀ i, Cover M (P i))
    (hd : ∀ x y x' y', (∀ i, P i x y ↔ P i x' y') →
      (Odd (x ∩ y).card ↔ Odd (x' ∩ y').card)) :
    2 ^ Fintype.card ι ≤ 4 * (4 * Fintype.card κ * M + 1) ^ Fintype.card κ := by
  classical
  let N := Fintype.card (Finset ι)
  let D := 4 * Fintype.card κ * M + 1
  have bound (s : Finset κ) (A B : Finset (Finset ι))
      (hfix : ∀ p ∈ A ×ˢ B, ∀ i ∉ s, P i p.1 p.2) :
      (A ×ˢ B).card ≤ 4 * N * D ^ s.card := by
    induction s using Finset.strongInductionOn generalizing A B with
    | _ s ih =>
      let R := A ×ˢ B
      let E (i : κ) := R.filter fun p => P i p.1 p.2
      let U := s.biUnion E
      have sub : U ⊆ R := by
        intro p hp
        obtain ⟨i, _, hi⟩ := mem_biUnion.mp hp
        exact (mem_filter.mp hi).1
      have hconst : ∀ p ∈ R \ U, ∀ q ∈ R \ U,
          Odd (p.1 ∩ p.2).card ↔ Odd (q.1 ∩ q.2).card := by
        intro p hp q hq
        have hx (z : Finset ι × Finset ι) (hz : z ∈ R \ U) (i : κ) :
            P i z.1 z.2 ↔ i ∉ s := by
          obtain ⟨hzR,hzU⟩ := mem_sdiff.mp hz
          exact ⟨fun h hi => hzU (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨hzR,h⟩⟩),
            hfix z hzR i⟩
        exact hd _ _ _ _ fun i => (hx p hp i).trans (hx q hq i).symm
      by_cases hsmall : 4 * U.card < R.card
      · apply (bias A B U sub hsmall hconst).trans
        exact Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _)
      have hn : s.Nonempty ∨ R.card = 0 := by
        by_cases h : s.Nonempty
        · exact Or.inl h
        · have hzero : U = ∅ := by simp [U, not_nonempty_iff_eq_empty.mp h]
          rw [hzero,card_empty] at hsmall
          exact Or.inr (by omega)
      rcases hn with hs | hzero
      · let C := 4 * N * D ^ (s.card - 1)
        have part (i : κ) (hi : i ∈ s) : (E i).card ≤ M * C := by
          obtain ⟨T,hT,hcov⟩ := hc i
          let piece (r : Finset (Finset ι) × Finset (Finset ι)) :=
            (A ∩ r.1) ×ˢ (B ∩ r.2)
          have hsub : E i ⊆ T.biUnion piece := by
            intro p hp
            obtain ⟨hR,hP⟩ := mem_filter.mp hp
            obtain ⟨ha,hb⟩ := mem_product.mp hR
            obtain ⟨r,hr,ha',hb'⟩ := (hcov _ _).mp hP
            exact mem_biUnion.mpr ⟨r,hr, mem_product.mpr
              ⟨mem_inter.mpr ⟨ha,ha'⟩,mem_inter.mpr ⟨hb,hb'⟩⟩⟩
          apply (card_le_card hsub).trans
          apply le_trans _ (Nat.mul_le_mul_right C hT)
          apply card_biUnion_le_card_mul
          intro r hr
          unfold C
          rw [← card_erase_of_mem hi]
          apply ih (s.erase i) (erase_ssubset hi) (A ∩ r.1) (B ∩ r.2)
          intro p hp j hj
          obtain ⟨ha,hb⟩ := mem_product.mp hp
          obtain ⟨ha,ha'⟩ := mem_inter.mp ha
          obtain ⟨hb,hb'⟩ := mem_inter.mp hb
          by_cases h : j = i
          · subst j
            exact (hcov _ _).mpr ⟨r,hr,ha',hb'⟩
          · exact hfix p (mem_product.mpr ⟨ha,hb⟩) j (fun h' => hj (mem_erase.mpr ⟨h,h'⟩))
        have hg : U.card ≤ Fintype.card κ * (M * C) :=
          (card_biUnion_le_card_mul s E _ part).trans
            (Nat.mul_le_mul_right _ (card_le_univ s))
        have hs' : D ^ s.card = D ^ (s.card - 1) * D := by
          rw [← pow_succ, Nat.sub_add_cancel (card_pos.mpr hs)]
        calc
          _ ≤ 4 * U.card := le_of_not_gt hsmall
          _ ≤ 4 * (Fintype.card κ * (M * C)) := Nat.mul_le_mul_left _ hg
          _ = C * (4 * Fintype.card κ * M) := by ring
          _ ≤ C * D := Nat.mul_le_mul_left _ (Nat.le_succ _)
          _ = _ := by unfold C; rw [hs', mul_assoc]
      · change R.card ≤ _
        rw [hzero]
        exact Nat.zero_le _
  have h := bound univ univ univ (by simp)
  rw [card_product, card_univ, card_univ] at h
  change N * N ≤ 4 * N * D ^ Fintype.card κ at h
  rw [mul_comm 4, mul_assoc] at h
  have hpos : 0 < N := Fintype.card_pos
  have hn := Nat.le_of_mul_le_mul_left h hpos
  simpa only [N, Fintype.card_finset, D] using hn


end SquareRect
