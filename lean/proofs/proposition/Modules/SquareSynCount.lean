import SquareSynMarks

namespace Syn37448

variable {n : ℕ}

def input (P : Image37448 n n 4) : Mask n := {x | P x = 1 ∧ P x.swap = 2}

def wt (P : Image37448 n n 4) (i j : Fin n) :=
  if P (i,j) = 1 ∧ P (j,i) = 2 then (1 : ℕ) else 0

theorem wt_iff (P : Image37448 n n 4) (i j : Fin n) :
    (i,j) ∈ input P ↔ Odd (wt P i j) := by
  change (P (i,j) = 1 ∧ P (j,i) = 2) ↔ _
  unfold wt
  split <;> simp_all

def checks (axis : Cell n → Cell n → Prop) (f g : Mask n) :=
  (∀ x, (¬∃ z, axis z x) → (x ∈ g ↔ x ∈ f)) ∧
  (∀ x y, axis x y → (y ∈ g ↔ (x ∈ g ↔ y ∉ f)))

def accept (V : Mask n) := ∀ x, (¬∃ z, rt x z) → (¬∃ z, dn x z) → x ∈ V

theorem horizontal (f g : Mask n) :
    checks rt f g ↔ ∀ i : Fin n, Run (fun j => (i,j) ∈ f) (fun j => (i,j) ∈ g) := by
  constructor
  · rintro ⟨h, k⟩ i
    exact ⟨fun j hj => h (i,j) ((noRt _).mpr hj),
      fun j l hjl => k (i,j) (i,l) ⟨rfl, hjl⟩⟩
  · intro h
    constructor
    · exact fun x hx => (h x.1).1 x.2 ((noRt _).mp hx)
    · rintro ⟨i,j⟩ ⟨k,l⟩ ⟨e, hj⟩
      change i = k at e
      subst k
      exact (h i).2 j l hj

theorem vertical (f g : Mask n) :
    checks dn f g ↔ ∀ j : Fin n, Run (fun i => (i,j) ∈ f) (fun i => (i,j) ∈ g) := by
  constructor
  · rintro ⟨h, k⟩ j
    exact ⟨fun i hi => h (i,j) ((noDn _).mpr hi),
      fun i l hil => k (i,j) (l,j) ⟨rfl, hil⟩⟩
  · intro h
    constructor
    · exact fun x hx => (h x.2).1 x.1 ((noDn _).mp hx)
    · rintro ⟨i,j⟩ ⟨k,l⟩ ⟨e, hi⟩
      change j = l at e
      subst l
      exact (h j).2 i k hi

def hor (P : Image37448 n n 4) : Mask n := {x | Odd (pref (wt P x.1) x.2)}
def ver (P : Image37448 n n 4) : Mask n :=
  {x | Odd (pref (fun i => pref (wt P i) x.2) x.1)}

theorem hor_iff (P : Image37448 n n 4) (H : Mask n) :
    checks rt (input P) H ↔ H = hor P := by
  rw [horizontal]
  constructor
  · intro h
    exact Set.ext fun x => (run_iff (wt P x.1) (fun j => (x.1,j) ∈ input P)
      (fun j => (x.1,j) ∈ H) (wt_iff P x.1)).mp (h x.1) x.2
  · intro he i
    rw [he]
    exact (run_iff (wt P i) (fun j => (i,j) ∈ input P)
      (fun j => (i,j) ∈ hor P) (wt_iff P i)).mpr fun _ => Iff.rfl

theorem ver_iff (P : Image37448 n n 4) (V : Mask n) :
    checks dn (hor P) V ↔ V = ver P := by
  rw [vertical]
  have c (j : Fin n) := run_iff (fun i => pref (wt P i) j)
    (fun i => (i,j) ∈ hor P) (fun i => (i,j) ∈ V) (fun _ => Iff.rfl)
  constructor
  · intro h
    exact Set.ext fun x => (c x.2).mp (h x.2) x.1
  · intro h j
    apply (c j).mpr
    rw [h]
    exact fun _ => Iff.rfl

def Goal (P : Image37448 n n 4) :=
  Odd (Finset.univ.filter (fun x : Cell n => P x = 1 ∧ P x.swap = 2)).card

theorem accept_iff (hn : 0 < n) (P : Image37448 n n 4) : accept (ver P) ↔ Goal P := by
  have s : (∑ i, ∑ j, wt P i j) =
      (Finset.univ.filter (fun x : Cell n => P x = 1 ∧ P x.swap = 2)).card := by
    let b (x : Cell n) := if P x = 1 ∧ P x.swap = 2 then (1 : ℕ) else 0
    calc
      _ = ∑ x, b x := (Fintype.sum_prod_type b).symm
      _ = _ := by simp only [b, Finset.sum_boole, Nat.cast_id]
  have c (x : Cell n) (h : ¬∃ z, rt x z) (k : ¬∃ z, dn x z) :
      x ∈ ver P ↔ Goal P := by
    change Odd (pref (fun i => pref (wt P i) x.2) x.1) ↔ _
    rw [pref_last _ _ ((endDn _).mp k)]
    simp only [pref_last _ x.2 ((endRt _).mp h), Goal, s]
  constructor
  · intro h
    let j : Fin n := ⟨n-1, by omega⟩
    have e : j.val+1 = n := by simp only [j]; omega
    have u := (endRt (j,j)).mpr e
    have v := (endDn (j,j)).mpr e
    exact (c (j,j) u v).mp (h _ u v)
  · exact fun h x u v => (c x u v).mpr h

end Syn37448
