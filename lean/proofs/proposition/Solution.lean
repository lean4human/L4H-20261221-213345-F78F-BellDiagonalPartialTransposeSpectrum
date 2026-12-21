import Target

open scoped BigOperators

noncomputable def bellVectors : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ :=
  fun a b => bellSign (Fin.rev b) a.1 a.2

theorem bellVectors_column : bellVectors.conjTranspose * bellVectors =
    2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, bellVectors, bellSign,
      Fin.rev, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.one_apply]

theorem bellVectors_row : bellVectors * bellVectors.conjTranspose =
    2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
  ext i j
  rcases i with ⟨i₁,i₂⟩
  rcases j with ⟨j₁,j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    norm_num [Matrix.mul_apply, Matrix.conjTranspose_apply, bellVectors, bellSign,
      Fin.rev, Fin.sum_univ_four, Matrix.one_apply]

theorem wishpool_solution : wishpool_target_prop := by
  intro p _ hp
  refine ⟨bellVectors, bellVectors_column, bellVectors_row, ?_⟩
  have hc : ((p 0 : ℝ) : ℂ) + (p 1 : ℂ) + (p 2 : ℂ) + (p 3 : ℂ) = 1 := by
    exact_mod_cast (by simpa [Fin.sum_univ_four, add_assoc] using hp : p 0+p 1+p 2+p 3=1)
  ext i b
  rcases i with ⟨i₁,i₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases b <;>
    norm_num [Matrix.mul_apply, Matrix.mul_diagonal, partialTransposeA, bellMixture,
      bellVectors, bellSign, Fin.rev, Fintype.sum_prod_type, Fin.sum_univ_two,
      Fin.sum_univ_four] <;>
    first | linear_combination hc / 2 | linear_combination -hc / 2
