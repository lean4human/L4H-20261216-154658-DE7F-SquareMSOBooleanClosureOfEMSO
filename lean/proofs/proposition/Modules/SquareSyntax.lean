import SquareSynCount

namespace Syn37448

open Matrix37448
abbrev F := Matrix37448 4 8
variable {n r : ℕ}

def imp (p q : F r) : F r := neg (conj p (neg q))
def eqv (p q : F r) : F r := conj (imp p q) (imp q p)
def allC (p : F (r+1)) : F r := neg (someCell (neg p))

variable (P : Image37448 n n 4) (U : Fin 8 → Mask n) (e : Fin r → Cell n)

theorem imp_spec (p q : F r) :
    interpret37448 P U (imp p q) e ↔ (interpret37448 P U p e → interpret37448 P U q e) := by
  simp [imp, interpret37448]

theorem eqv_spec (p q : F r) :
    interpret37448 P U (eqv p q) e ↔ (interpret37448 P U p e ↔ interpret37448 P U q e) := by
  simp only [eqv, interpret37448, imp_spec, iff_iff_implies_and_implies]

theorem allC_spec (p : F (r+1)) :
    interpret37448 P U (allC p) e ↔ ∀ x, interpret37448 P U p (Fin.cases x e) := by
  simp [allC, interpret37448]

def seedF : F 0 :=
  conj (allC (imp (neg (someCell (right 0 1))) (imp (neg (someCell (down 0 1))) (marked 0 4))))
    (allC (allC (allC (imp (marked 2 4) (imp (right 2 1) (imp (down 1 0) (marked 0 4)))))))

def rowF (i : Fin 8) : F 0 :=
  conj (allC (allC (imp (right 1 0) (eqv (marked 1 i) (marked 0 i)))))
    (allC (allC (imp (marked 1 i) (imp (marked 0 i) (imp (neg (someCell (right 0 2)))
      (imp (neg (someCell (right 0 1))) (same 1 0)))))))

def colF (i : Fin 8) : F 0 :=
  conj (allC (allC (imp (down 1 0) (eqv (marked 1 i) (marked 0 i)))))
    (allC (allC (imp (marked 1 i) (imp (marked 0 i) (imp (neg (someCell (down 0 2)))
      (imp (neg (someCell (down 0 1))) (same 1 0)))))))

def pairF (i j : Fin 8) : F 0 :=
  conj (conj (rowF i) (colF j))
    (someCell (conj (marked 0 4) (conj (marked 0 i) (marked 0 j))))

def testF : F 0 :=
  imp (pairF 0 1) (imp (pairF 2 3) (allC (allC
    (imp (marked 1 0) (imp (marked 1 3) (imp (marked 0 2) (imp (marked 0 1)
      (eqv (marked 1 5) (conj (ink 1 1) (ink 0 2))))))))))

def runF (d : Bool) (f g : Fin 8) : F 0 :=
  let axis : Fin 2 → Fin 2 → F 2 := if d then down else right
  conj (allC (imp (neg (someCell (axis 0 1))) (eqv (marked 0 g) (marked 0 f))))
    (allC (allC (imp (axis 1 0)
      (eqv (marked 0 g) (eqv (marked 1 g) (neg (marked 0 f)))))))

def endF : F 0 :=
  allC (imp (neg (someCell (right 1 0))) (imp (neg (someCell (down 1 0))) (marked 0 7)))

def matrix : F 0 :=
  conj seedF (conj (runF false 5 6) (conj (runF true 6 7) (conj endF testF)))

def sentence : Sentence37448 4 true 2 0 := .block 4 (.block 4 (.body matrix))

-- The first four entries are universal row and column markers.
-- The last four are the diagonal, products and two prefix arrays.
def test (D T : Mask n) (V : Fin 4 → Mask n) :=
  pairTest D (V 0) (V 1) → pairTest D (V 2) (V 3) →
    ∀ x y : Cell n, x ∈ V 0 → x ∈ V 3 → y ∈ V 2 → y ∈ V 1 →
      (x ∈ T ↔ P x = 1 ∧ P y = 2)

private theorem seed_spec : interpret37448 P U seedF Fin.elim0 ↔ Seed (U 4) := by
  simp only [seedF, allC_spec, imp_spec, interpret37448]
  unfold Seed
  simp only [← noRt, ← noDn]
  rfl

private theorem pair_spec (i j : Fin 8) :
    interpret37448 P U (pairF i j) Fin.elim0 ↔ pairTest (U 4) (U i) (U j) := by
  simp only [pairF, rowF, colF, allC_spec, imp_spec, eqv_spec, interpret37448, pairTest, and_assoc]
  rfl

private theorem matrix_spec (A V : Fin 4 → Mask n) :
    interpret37448 P (Fin.addCases V (Fin.addCases A Fin.elim0)) matrix Fin.elim0 ↔
    Seed (A 0) ∧ checks rt (A 1) (A 2) ∧ checks dn (A 2) (A 3) ∧ accept (A 3) ∧
      test P (A 0) (A 1) V := by
  simp only [matrix, seed_spec, runF, Bool.false_eq_true, ite_false, ite_true, endF, testF,
    pair_spec, allC_spec, imp_spec, eqv_spec, interpret37448]
  rfl

def four {α : Type} (a b c d : α) : Fin 4 → α :=
  Fin.cases a (Fin.cases b (Fin.cases c (fun _ => d)))

theorem test_sound {D T : Mask n} (h : Seed D) (ht : ∀ V, test P D T V) : T = input P := by
  apply Set.ext
  intro x
  exact ht (four (row x.1) (col x.1) (row x.2) (col x.2))
    (pair_canonical _ (seed_sound h x.1)) (pair_canonical _ (seed_sound h x.2))
    x x.swap rfl rfl rfl rfl

theorem test_complete (V : Fin 4 → Mask n) : test P (diagonal n) (input P) V := by
  intro h1 h2 x y a b c d
  have e : x.swap = y := Prod.ext (pair_unique h2 c b).symm (pair_unique h1 a d)
  subst y
  rfl

theorem sentence_spec (hn : 0 < n) : holds37448 P sentence Fin.elim0 ↔ Goal P := by
  simp only [sentence, holds37448, ite_true, Bool.not_true, Bool.false_eq_true, ite_false,
    matrix_spec]
  constructor
  · rintro ⟨A, h⟩
    obtain ⟨hd, hh, hv, ha, _⟩ := h A
    have t := test_sound P hd (fun V => (h V).2.2.2.2)
    rw [t, hor_iff] at hh
    rw [hh, ver_iff] at hv
    rw [hv] at ha
    exact (accept_iff hn P).mp ha
  · intro h
    refine ⟨four (diagonal n) (input P) (hor P) (ver P), fun V =>
      ⟨seed_complete, (hor_iff P _).mpr rfl, (ver_iff P _).mpr rfl,
       (accept_iff hn P).mpr h, test_complete P V⟩⟩

end Syn37448

theorem squareSyntax37448 :
    ∃ p : Sentence37448 4 true 2 0, ∀ n, 0 < n → ∀ P : Image37448 n n 4,
      holds37448 P p Fin.elim0 ↔
        Odd (Finset.univ.filter (fun x : Cell37448 n n => P x = 1 ∧ P x.swap = 2)).card :=
  ⟨Syn37448.sentence, fun _ hn P => Syn37448.sentence_spec P hn⟩
