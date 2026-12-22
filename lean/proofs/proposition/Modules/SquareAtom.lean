import SquareBody
import SquareNote
import SquareRecord
import SquareInput

namespace SqLocal
open SqInput
open scoped Classical

abbrev Atom := Sentence37448 4 true 1 0

theorem atom_cover (a : Atom) : ∃ k : ℕ, ∀ s : ℕ,
    SquareRect.Cover (2^(k*s)) (fun x y : Bits s => holds37448 (pic x y) a Fin.elim0) := by
  cases a with
  | block t a =>
    cases a with
    | body p =>
      obtain ⟨k,hk⟩ := note_bound (Ink 4 (t+0)) (depth p)
      refine ⟨k,?_⟩
      intro s
      let ext (w : Marks (s+s) t) : Marks (s+s) (t+0) := Fin.addCases w Fin.elim0
      let ok (x y : Bits s) (w : Marks (s+s) t) :=
        interpret37448 (pic x y) (ext w) p Fin.elim0
      let recd (x y : Bits s) (w : Marks (s+s) t) :=
        note (depth p) (dye (pic x y) (ext w))
      have spec (x y : Bits s) :
          holds37448 (pic x y) (.block t (.body p) : Atom) Fin.elim0 ↔ ∃ w, ok x y w := by
        simp only [holds37448, ite_true]
        exact Iff.rfl
      have cross : ∀ x y x' y' w v, ok x y w → ok x' y' v → recd x y w = recd x' y' v →
          holds37448 (pic x y') (.block t (.body p) : Atom) Fin.elim0 := by
        intro x y x' y' w v hw _ eq
        let u : Marks (s+s) t := fun i => {z | if z.1.val < s then z ∈ w i else z ∈ v i}
        have h (z : Board s) (i : Fin (t+0)) :
            z ∈ ext u i ↔ if z.1.val < s then z ∈ ext w i else z ∈ ext v i := by
          cases i using Fin.addCases with
          | left j => simp only [ext,Fin.addCases_left]; exact Iff.rfl
          | right j => exact Fin.elim0 j
        apply (spec x y').mpr
        refine ⟨u,?_⟩
        have g : balanced (depth p) (dye (pic x y') (ext u)) (dye (pic x y) (ext w)) := by
          refine glue (B := dye (pic x' y') (ext v)) eq ?_ ?_
          · intro z hz
            refine Prod.ext (top x y' y z hz) (Set.ext fun i => ?_)
            exact (h z i).trans (by rw [ite_eq_left hz]; exact Iff.rfl)
          intro z hz
          refine Prod.ext (bot x x' y' z hz) (Set.ext fun i => ?_)
          exact (h z i).trans (by rw [ite_eq_right (Nat.not_lt_of_ge hz)]; exact Iff.rfl)
        exact (local_body p g).mpr hw
      obtain ⟨R,hR,h⟩ := by_record _ ok recd spec cross
      exact ⟨R,hR.trans (hk s),h⟩

end SqLocal
