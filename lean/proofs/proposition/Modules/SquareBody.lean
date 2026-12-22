import SquareLink

namespace SqLocal
variable {n k R r a t : ℕ} {C : Type} {A B : Grid n → C}
  {e f : Fin k → Grid n}

theorem extend_env (h : aligned R A B e f) (b : r+r ≤ R)
    (c : balanced R A B) (x : Grid n) :
    ∃ u, aligned r A B (Fin.cases x e) (Fin.cases u f) := by
  obtain ⟨u,d,l⟩ := extend_point h b c x
  have z := h.weaken (show r ≤ R by omega)
  refine ⟨u,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact d
    | succ i => exact z.1 i
  intro i j
  cases i using Fin.cases <;> cases j using Fin.cases
  · intro _
    exact ⟨rfl,rfl⟩
  · rename_i j
    intro a
    exact (l j (a.imp close.symm close.symm)).rev
  · rename_i i
    exact l i
  · rename_i i j
    exact z.2 i j

abbrev Ink (a t : ℕ) := Fin a × Set (Fin t)
abbrev Marks (n t : ℕ) := Fin t → Set (Grid n)
def dye (P : Image37448 n n a) (U : Marks n t) (x : Grid n) : Ink a t :=
  (P x,{i | x ∈ U i})

def depth : {k : ℕ} → Matrix37448 a t k → ℕ
  | _, .neg p => depth p
  | _, .conj p q => max (depth p) (depth q)
  | _, .someCell p => depth p + depth p
  | _, _ => 1

theorem agree (p : Matrix37448 a t k)
    {P Q : Image37448 n n a} {U V : Marks n t}
    (bal : balanced (depth p) (dye P U) (dye Q V))
    (env : aligned (depth p) (dye P U) (dye Q V) e f) :
    interpret37448 P U p e ↔ interpret37448 Q V p f := by
  induction p generalizing P Q U V with
  | same i j =>
    simp only [interpret37448]
    constructor
    · intro eq
      have m := env.2 i j (Or.inl (by rw [eq]; exact close.refl _ _))
      rw [eq] at m
      exact m.unique
    intro eq
    have m := env.symm.2 i j (Or.inl (by rw [eq]; exact close.refl _ _))
    rw [eq] at m
    exact m.unique
  | right i j =>
    simp only [interpret37448]
    constructor
    · rintro ⟨a,b⟩
      have d := env.2 i j (Or.inl (by simp only [depth,close]; omega))
      unfold shift at d
      exact ⟨Fin.ext (by omega),by omega⟩
    rintro ⟨a,b⟩
    have d := env.symm.2 i j (Or.inl (by simp only [depth,close]; omega))
    unfold shift at d
    exact ⟨Fin.ext (by omega),by omega⟩
  | down i j =>
    simp only [interpret37448]
    constructor
    · rintro ⟨a,b⟩
      have d := env.2 i j (Or.inl (by simp only [depth,close]; omega))
      unfold shift at d
      exact ⟨Fin.ext (by omega),by omega⟩
    rintro ⟨a,b⟩
    have d := env.symm.2 i j (Or.inl (by simp only [depth,close]; omega))
    unfold shift at d
    exact ⟨Fin.ext (by omega),by omega⟩
  | ink i v =>
    have m : P (e i) = Q (f i) := congrArg Prod.fst (env.1 i).color
    simp only [interpret37448,m]
  | marked i v =>
    exact Set.ext_iff.mp (congrArg Prod.snd (env.1 i).color) v
  | neg p ih => exact not_congr (ih bal env)
  | conj p q ih jh =>
    have b : depth p ≤ depth (.conj p q) := Nat.le_max_left _ _
    have d : depth q ≤ depth (.conj p q) := Nat.le_max_right _ _
    exact and_congr (ih (bal.weaken b) (env.weaken b)) (jh (bal.weaken d) (env.weaken d))
  | someCell p ih =>
    have b : depth p + depth p ≤ depth (.someCell p) := Nat.le_refl _
    have d : depth p ≤ depth (.someCell p) := by omega
    simp only [interpret37448]
    constructor
    · rintro ⟨x,hx⟩
      obtain ⟨u,eu⟩ := extend_env env b bal x
      exact ⟨u,(ih (bal.weaken d) eu).mp hx⟩
    rintro ⟨u,hu⟩
    obtain ⟨x,ex⟩ := extend_env env.symm b bal.symm u
    exact ⟨x,(ih (bal.weaken d) ex.symm).mpr hu⟩

theorem local_body (p : Matrix37448 a t 0) {P Q : Image37448 n n a} {U V : Marks n t}
    (bal : balanced (depth p) (dye P U) (dye Q V)) :
    interpret37448 P U p Fin.elim0 ↔ interpret37448 Q V p Fin.elim0 :=
  agree p bal ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩

end SqLocal
