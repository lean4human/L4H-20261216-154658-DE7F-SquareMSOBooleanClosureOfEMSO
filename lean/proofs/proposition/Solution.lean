import Target
import SquareSeparate
import SquareSyntax

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro claim
  obtain ⟨p,ip⟩ := squareSyntax37448
  obtain ⟨q,hq⟩ := claim 4 (by decide) 2 p
  exact SqLocal.separate p ip q hq
