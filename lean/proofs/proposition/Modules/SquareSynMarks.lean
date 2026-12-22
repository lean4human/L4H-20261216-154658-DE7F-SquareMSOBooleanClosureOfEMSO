import Target
import SquareSynParity

namespace Syn37448

abbrev Cell (n : ℕ) := Cell37448 n n
abbrev Mask (n : ℕ) := Set (Cell n)
variable {n : ℕ}

def rt (x y : Cell n) := x.1 = y.1 ∧ step x.2 y.2
def dn (x y : Cell n) := x.2 = y.2 ∧ step x.1 y.1

def along (axis : Cell n → Cell n → Prop) (u : Mask n) :=
  ∀ x y, axis x y → (x ∈ u ↔ y ∈ u)

def oneOn (axis : Cell n → Cell n → Prop) (u : Mask n) :=
  ∀ x y, x ∈ u → y ∈ u → (¬∃ z, axis z x) → (¬∃ z, axis z y) → x = y

def row (i : Fin n) : Mask n := {x | x.1 = i}
def col (j : Fin n) : Mask n := {x | x.2 = j}

def pairTest (D R C : Mask n) :=
  along rt R ∧ oneOn rt R ∧ along dn C ∧ oneOn dn C ∧
    ∃ z, z ∈ D ∧ z ∈ R ∧ z ∈ C

theorem noRt (x : Cell n) : (¬∃ z, rt z x) ↔ x.2.val = 0 := by
  constructor
  · intro h
    by_contra hx
    exact h ⟨(x.1, ⟨x.2.val-1, by omega⟩), rfl, by simp only [step]; omega⟩
  · rintro hx ⟨z, _, h⟩
    unfold step at h
    omega

theorem noDn (x : Cell n) : (¬∃ z, dn z x) ↔ x.1.val = 0 := by
  constructor
  · intro h
    by_contra hx
    exact h ⟨(⟨x.1.val-1, by omega⟩, x.2), rfl, by simp only [step]; omega⟩
  · rintro hx ⟨z, _, h⟩
    unfold step at h
    omega

theorem endRt (x : Cell n) : (¬∃ z, rt x z) ↔ x.2.val + 1 = n := by
  constructor
  · intro h
    by_contra hx
    exact h ⟨(x.1, ⟨x.2.val+1, by omega⟩), rfl, rfl⟩
  · rintro hx ⟨z, _, h⟩
    unfold step at h
    omega

theorem endDn (x : Cell n) : (¬∃ z, dn x z) ↔ x.1.val + 1 = n := by
  constructor
  · intro h
    by_contra hx
    exact h ⟨(⟨x.1.val+1, by omega⟩, x.2), rfl, rfl⟩
  · rintro hx ⟨z, _, h⟩
    unfold step at h
    omega

theorem pair_canonical {D : Mask n} (i : Fin n) (hi : (i,i) ∈ D) :
    pairTest D (row i) (col i) := by
  refine ⟨?_, ?_, ?_, ?_, ⟨(i,i), hi, rfl, rfl⟩⟩
  · intro x y h
    exact iff_of_eq (congrArg (fun k => k = i) h.1)
  · intro x y hx hy h1 h2
    exact Prod.ext (Eq.trans hx (Eq.symm hy))
      (Fin.ext (((noRt x).mp h1).trans ((noRt y).mp h2).symm))
  · intro x y h
    exact iff_of_eq (congrArg (fun k => k = i) h.1)
  · intro x y hx hy h1 h2
    exact Prod.ext (Fin.ext (((noDn x).mp h1).trans ((noDn y).mp h2).symm))
      (Eq.trans hx (Eq.symm hy))

def diagonal (n : ℕ) : Mask n := {x | x.1 = x.2}

theorem pair_unique {R C : Mask n} (h : pairTest (diagonal n) R C)
    {x y : Cell n} (hx : x ∈ R) (hy : y ∈ C) : x.1 = y.2 := by
  obtain ⟨hR, hr, hC, hc, z, hz, hzR, hzC⟩ := h
  let o : Fin n := ⟨0, Nat.zero_lt_of_lt x.1.isLt⟩
  have rr (i j : Fin n) : (i,o) ∈ R ↔ (i,j) ∈ R := by
    refine steps (p := fun k => (i,o) ∈ R ↔ (i,k) ∈ R) ?_ ?_ j
    · intro k hk
      rw [show k = o from Fin.ext hk]
    · exact fun k l hkl ih => ih.trans (hR (i,k) (i,l) ⟨rfl, hkl⟩)
  have cc (i j : Fin n) : (o,j) ∈ C ↔ (i,j) ∈ C := by
    refine steps (p := fun k => (o,j) ∈ C ↔ (k,j) ∈ C) ?_ ?_ i
    · intro k hk
      rw [show k = o from Fin.ext hk]
    · exact fun k l hkl ih => ih.trans (hC (k,j) (l,j) ⟨rfl, hkl⟩)
  have a := hr (x.1,o) (z.1,o) ((rr _ _).mpr hx) ((rr _ _).mpr hzR)
    ((noRt _).mpr rfl) ((noRt _).mpr rfl)
  have b := hc (o,z.2) (o,y.2) ((cc _ _).mpr hzC) ((cc _ _).mpr hy)
    ((noDn _).mpr rfl) ((noDn _).mpr rfl)
  have ea := congrArg Prod.fst a
  have eb := congrArg Prod.snd b
  exact ea.trans (Eq.trans hz eb)

def Seed (D : Mask n) : Prop :=
  (∀ x : Cell n, x.2.val = 0 → x.1.val = 0 → x ∈ D) ∧
  (∀ x y z : Cell n, x ∈ D → rt x y → dn y z → z ∈ D)

theorem seed_sound {D : Mask n} (h : Seed D) (i : Fin n) : (i,i) ∈ D := by
  refine steps (p := fun k => (k,k) ∈ D) ?_ ?_ i
  · exact fun j hj => h.1 (j,j) hj hj
  · exact fun j k hjk ih => h.2 (j,j) (j,k) (k,k) ih ⟨rfl,hjk⟩ ⟨rfl,hjk⟩

theorem seed_complete : Seed (diagonal n) := by
  constructor
  · intro x h1 h2
    exact Fin.ext (h2.trans h1.symm)
  · rintro x y z (he : x.1 = x.2) ⟨h1,h2⟩ ⟨h3,h4⟩
    unfold step at h2 h4
    change z.1 = z.2
    omega

end Syn37448
