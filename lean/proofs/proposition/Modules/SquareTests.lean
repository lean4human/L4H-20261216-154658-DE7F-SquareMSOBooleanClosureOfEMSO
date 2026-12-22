import SquareAtom
import Mathlib.Data.Fintype.Sum

namespace SqLocal
open SqInput

theorem tests (q : Combination37448 4) :
    ∃ (κ : Type) (_ : Fintype κ) (L : κ → Atom) (C : ℕ),
    (∀ s : ℕ, ∀ i, SquareRect.Cover (2^(C*s))
      (fun x y : Bits s => holds37448 (pic x y) (L i) Fin.elim0)) ∧
    ∀ n : ℕ, ∀ P Q : Image37448 n n 4,
      (∀ i, holds37448 P (L i) Fin.elim0 ↔ holds37448 Q (L i) Fin.elim0) →
      (eval37448 P q ↔ eval37448 Q q) := by
  induction q with
  | atom a =>
    obtain ⟨c,h⟩ := atom_cover a
    exact ⟨Unit,inferInstance,fun _ => a,c,fun s _ => h s,fun _ _ _ e => e ()⟩
  | neg p ih =>
    obtain ⟨κ,i,l,c,h,e⟩ := ih
    exact ⟨κ,i,l,c,h,fun n P Q eq => not_congr (e n P Q eq)⟩
  | conj p q ih jh =>
    obtain ⟨κ,i,l,c,h,e⟩ := ih
    obtain ⟨τ,j,m,d,g,f⟩ := jh
    let _ := i
    let _ := j
    refine ⟨κ ⊕ τ,inferInstance,Sum.elim l m,max c d,?_,?_⟩
    · intro s a
      cases a with
      | inl r =>
        obtain ⟨R,hR,v⟩ := h s r
        exact ⟨R,hR.trans (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_right s (Nat.le_max_left c d))),v⟩
      | inr r =>
        obtain ⟨R,hR,v⟩ := g s r
        exact ⟨R,hR.trans (Nat.pow_le_pow_right (by decide)
          (Nat.mul_le_mul_right s (Nat.le_max_right c d))),v⟩
    intro n P Q eq
    exact and_congr (e n P Q (fun r => eq (.inl r))) (f n P Q (fun r => eq (.inr r)))

end SqLocal
