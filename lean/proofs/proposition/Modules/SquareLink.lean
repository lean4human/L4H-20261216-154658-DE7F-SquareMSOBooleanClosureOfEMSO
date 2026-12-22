import SquarePattern
import Mathlib.Data.Finset.Card

namespace SqLocal
variable {n k R r : ℕ} {C : Type} {A B : Grid n → C}
  {e f : Fin k → Grid n} {x u : Grid n}

def aligned (R : ℕ) (A B : Grid n → C) (e f : Fin k → Grid n) :=
  (∀ i, same R A B (e i) (f i)) ∧
  ∀ i j, close R (e i) (e j) ∨ close R (f i) (f j) → shift (e i) (e j) (f i) (f j)

theorem aligned.symm (a : aligned R A B e f) : aligned R B A f e :=
  ⟨fun i => (a.1 i).symm,fun i j h => (a.2 i j h.symm).symm⟩

theorem aligned.weaken (a : aligned R A B e f) (b : r ≤ R) : aligned r A B e f :=
  ⟨fun i => (a.1 i).weaken b,fun i j h =>
    a.2 i j (h.imp (fun c => c.weaken b) (fun c => c.weaken b))⟩

def link (r : ℕ) (e f : Fin k → Grid n) (x u : Grid n) :=
  ∀ i, close r (e i) x ∨ close r (f i) u → shift (e i) x (f i) u

theorem link.symm (a : link r e f x u) : link r f e u x :=
  fun i h => (a i h.symm).symm

def nearOld (r : ℕ) (e : Fin k → Grid n) (x : Grid n) := ∃ i, close r (e i) x

theorem nearby (a : aligned R A B e f) (b : r+r ≤ R) (h : nearOld r e x) :
    ∃ u, same r A B x u ∧ link r e f x u ∧ nearOld r f u := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨u,d,_⟩ := (a.1 i).1 x (hi.weaken (by omega))
  have hu := d.transfer hi
  refine ⟨u,(a.1 i).move hi d b,?_,i,hu⟩
  intro j hj
  exact (a.2 j i (hj.imp (fun v => (v.plus hi.symm).weaken b)
    (fun v => (v.plus hu.symm).weaken b))).comp d

theorem extend_point (a : aligned R A B e f) (b : r+r ≤ R)
    (c : balanced R A B) (x : Grid n) :
    ∃ u, same r A B x u ∧ link r e f x u := by
  classical
  by_cases hx : nearOld r e x
  · obtain ⟨u,hu,hf,_⟩ := nearby a b hx
    exact ⟨u,hu,hf⟩
  let p := pat r A x
  let S := centers r A p
  let T := centers r B p
  have card : T.card = S.card := (c r (by omega) p).symm
  by_cases good : ∃ u ∈ T, ¬nearOld r f u
  · obtain ⟨u,hu,hn⟩ := good
    refine ⟨u,same_iff.mpr (mem_centers.mp hu).symm,?_⟩
    intro i h
    exact (h.elim (fun t => hx ⟨i,t⟩) (fun t => hn ⟨i,t⟩)).elim
  have all : ∀ u ∈ T, ∃ y, same r B A u y ∧ link r f e u y ∧ nearOld r e y :=
    fun u hu => nearby a.symm b (by by_contra bad; exact good ⟨u,hu,bad⟩)
  let g : Grid n → Grid n := fun u => if h : u ∈ T then (all u h).choose else x
  have prop (u) (hu : u ∈ T) : same r B A u (g u) ∧ link r f e u (g u) ∧ nearOld r e (g u) := by
    dsimp only [g]
    rw [dite_eq_left hu]
    exact (all u hu).choose_spec
  have sub : T.card ≤ (S.erase x).card := by
    apply Finset.card_le_card_of_injOn g
    · intro u hu
      obtain ⟨h,_,d⟩ := prop u hu
      exact Finset.mem_erase.mpr ⟨fun eq => hx (eq ▸ d),
        mem_centers.mpr ((same_iff.mp h).symm.trans (mem_centers.mp hu))⟩
    intro u hu v hv eq
    obtain ⟨i,hi⟩ := (prop u hu).2.2
    have z := (prop u hu).2.1 i (Or.inr hi)
    have w := (prop v hv).2.1 i (Or.inr (eq ▸ hi))
    rw [← eq] at w
    exact (z.symm.rev.comp w.symm).unique
  have mem : x ∈ S := mem_centers.mpr rfl
  have lt := Finset.card_lt_card (Finset.erase_ssubset mem)
  omega

end SqLocal
