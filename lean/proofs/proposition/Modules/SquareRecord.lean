import SquareRectDef
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Image

namespace SqLocal

theorem by_record {α K W : Type} [Fintype α] [Fintype K]
    (L : α → α → Prop) (ok : α → α → W → Prop) (record : α → α → W → K)
    (spec : ∀ x y, L x y ↔ ∃ w, ok x y w)
    (cross : ∀ x y x' y' w v, ok x y w → ok x' y' v →
      record x y w = record x' y' v → L x y') :
    SquareRect.Cover (Fintype.card K) L := by
  classical
  let X (k : K) := Finset.univ.filter (fun x => ∃ y w, ok x y w ∧ record x y w = k)
  let Y (k : K) := Finset.univ.filter (fun y => ∃ x w, ok x y w ∧ record x y w = k)
  refine ⟨Finset.univ.image (fun k => (X k,Y k)), ?_, ?_⟩
  · exact Finset.card_image_le.trans (le_of_eq Finset.card_univ)
  intro x y
  constructor
  · intro h
    obtain ⟨w,hw⟩ := (spec x y).mp h
    let k := record x y w
    exact ⟨(X k,Y k),Finset.mem_image.mpr ⟨k,Finset.mem_univ k,rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ x,y,w,hw,rfl⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ y,x,w,hw,rfl⟩⟩
  rintro ⟨r,hr,hx,hy⟩
  obtain ⟨k,_,rfl⟩ := Finset.mem_image.mp hr
  change x ∈ X k at hx
  change y ∈ Y k at hy
  obtain ⟨y',w,hw,ew⟩ := (Finset.mem_filter.mp hx).2
  obtain ⟨x',v,hv,ev⟩ := (Finset.mem_filter.mp hy).2
  exact cross x y' x' y w v hw hv (ew.trans ev.symm)

end SqLocal
