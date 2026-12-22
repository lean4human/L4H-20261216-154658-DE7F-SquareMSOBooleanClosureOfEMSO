import SquareTests
import SquareGrowth
import SquareRect

namespace SqLocal
open SqInput

theorem obstruction (q : Combination37448 4)
    (agreeIP : ∀ s : ℕ, 0 < s → ∀ x y : Bits s,
      Odd (x ∩ y).card ↔ eval37448 (pic x y) q) : False := by
  obtain ⟨κ,inst,L,C,covers,determines⟩ := tests q
  let _ := inst
  obtain ⟨s,hs,large⟩ := grow C (Fintype.card κ)
  have small := SquareRect.lower_bound
    (fun i x y => holds37448 (pic (s := s) x y) (L i) Fin.elim0) (covers s)
    (fun x y x' y' h => (agreeIP s hs x y).trans
      ((determines _ _ _ h).trans (agreeIP s hs x' y').symm))
  rw [Fintype.card_prod,Fintype.card_fin] at small
  exact Nat.not_lt_of_ge small large

theorem separate (p : Sentence37448 4 true 2 0)
    (ip : ∀ n, 0 < n → ∀ P : Image37448 n n 4,
      holds37448 P p Fin.elim0 ↔ Odd (Finset.univ.filter
        (fun z : Cell37448 n n => P z = 1 ∧ P z.swap = 2)).card)
    (q : Combination37448 4)
    (sameOn : ∀ n, 0 < n → ∀ P : Image37448 n n 4,
        holds37448 P p Fin.elim0 ↔ eval37448 P q) : False := by
  apply obstruction q
  intro s hs x y
  have pos : 0 < s+s := by omega
  have actual := ip (s+s) pos (pic x y)
  rw [correct x y] at actual
  exact actual.symm.trans (sameOn (s+s) pos _)

end SqLocal
