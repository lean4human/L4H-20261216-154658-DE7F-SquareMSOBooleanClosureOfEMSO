import SquarePattern
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

namespace SqLocal
open scoped Classical
variable {s R : ℕ} {C : Type}

abbrev Board (s : ℕ) := Grid (s+s)
abbrev EdgeKey (R s : ℕ) := Fin (R+R) × Fin (s+s)
abbrev Note (C : Type) (R s : ℕ) :=
  (EdgeKey R s → Option C) × (Index C R → Fin ((s+s)*(s+s)+1))

noncomputable def border (R : ℕ) (A : Board s → C) (k : EdgeKey R s) : Option C :=
  if h : R ≤ k.1.val+s ∧ k.1.val+s-R < s+s then
    some (A (⟨k.1.val+s-R,h.2⟩,k.2))
  else none

noncomputable def lower (R : ℕ) (A : Board s → C) (i : Index C R) :=
  (centers i.1.val A i.2).filter (fun x => s ≤ x.1.val)

noncomputable def note (R : ℕ) (A : Board s → C) : Note C R s :=
  (border R A, fun i => ⟨(lower R A i).card, by
    have m := Finset.card_le_univ (lower R A i)
    simpa only [Board,Grid,Cell37448,Fintype.card_prod,Fintype.card_fin] using Nat.lt_succ_of_le m⟩)

variable {A B D : Board s → C}

theorem strip (c : note R A = note R B) (z : Board s)
    (h : s ≤ z.1.val+R) (k : z.1.val < s+R) : A z = B z := by
  let j : Fin (R+R) := ⟨z.1.val+R-s,by omega⟩
  have m : j.val+s = z.1.val+R := by dsimp [j]; omega
  have d : R ≤ j.val+s ∧ j.val+s-R < s+s := by
    have := z.1.isLt
    omega
  have eq : border R A (j,z.2) = border R B (j,z.2) :=
    congrFun (congrArg Prod.fst c) _
  simp only [border,dite_eq_left d,Option.some.injEq] at eq
  have q : ((⟨j.val+s-R,d.2⟩,z.2) : Board s) = z :=
    Prod.ext (Fin.ext (by dsimp; omega)) rfl
  rw [q] at eq
  exact eq

theorem around {r n : ℕ} {a b : Grid n → C} {x : Grid n}
    (h : ∀ z, close r x z → a z = b z) : pat r a x = pat r b x := by
  apply same_iff.mp
  exact ⟨fun z hz => ⟨z,⟨Nat.add_comm _ _,Nat.add_comm _ _⟩,h z hz⟩,fun z hz => ⟨z,⟨Nat.add_comm _ _,Nat.add_comm _ _⟩,(h z hz).symm⟩⟩

theorem glue (c : note R A = note R B)
    (up : ∀ z : Board s, z.1.val < s → D z = A z)
    (dn : ∀ z : Board s, s ≤ z.1.val → D z = B z) : balanced R D A := by
  intro r hr p
  let i : Index C R := ⟨⟨r,by omega⟩,p⟩
  have eq : (lower R A i).card = (lower R B i).card :=
    congrArg Fin.val (congrFun (congrArg Prod.snd c) i)
  have U : (centers r D p).filter (fun x => ¬ s ≤ x.1.val) =
           (centers r A p).filter (fun x => ¬ s ≤ x.1.val) := by
    ext x
    simp only [Finset.mem_filter,mem_centers]
    by_cases hx : s ≤ x.1.val
    · simp [hx]
    have d : pat r D x = pat r A x := by
      apply around
      intro z hz
      unfold close at hz
      by_cases a : s ≤ z.1.val
      · exact (dn z a).trans (strip c z (by omega) (by omega)).symm
      exact up z (by omega)
    rw [d]
  have L : lower R D i = lower R B i := by
    change (centers r D p).filter (fun x => s ≤ x.1.val) =
           (centers r B p).filter (fun x => s ≤ x.1.val)
    ext x
    simp only [Finset.mem_filter,mem_centers]
    by_cases hx : s ≤ x.1.val
    · have d : pat r D x = pat r B x := by
        apply around
        intro z hz
        unfold close at hz
        by_cases a : s ≤ z.1.val
        · exact dn z a
        exact (up z (by omega)).trans (strip c z (by omega) (by omega))
      rw [d]
    simp [hx]
  have bot : ((centers r D p).filter (fun x => s ≤ x.1.val)).card =
      ((centers r A p).filter (fun x => s ≤ x.1.val)).card :=
    (congrArg Finset.card L).trans eq.symm
  have a := Finset.card_filter_add_card_filter_not (s := centers r D p) (fun x => s ≤ x.1.val)
  have b := Finset.card_filter_add_card_filter_not (s := centers r A p) (fun x => s ≤ x.1.val)
  rw [bot,U] at a
  exact a.symm.trans b

end SqLocal
