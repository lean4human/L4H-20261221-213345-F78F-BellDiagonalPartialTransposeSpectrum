import Mathlib

open scoped BigOperators

def bellSign (b : Fin 4) (i j : Fin 2) : ℂ :=
  if b = 0 then (if i = j then 1 else 0)
  else if b = 1 then (if i = j then (if i = 0 then 1 else -1) else 0)
  else if b = 2 then (if i ≠ j then 1 else 0)
  else (if i ≠ j then (if i = 0 then 1 else -1) else 0)

noncomputable def bellMixture (p : Fin 4 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun a b => ∑ j, (p j : ℂ) * bellSign j a.1 a.2 * star (bellSign j b.1 b.2) / 2

def partialTransposeA (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun a b => M (b.1, a.2) (a.1, b.2)

/-- A complete orthogonal eigenbasis with each eigenvalue exactly one half
    minus its indexed Bell probability. The eigenvectors have squared norm two. -/
def wishpool_target_prop : Prop :=
  ∀ p : Fin 4 → ℝ, (∀ b, 0 ≤ p b) → (∑ b, p b) = 1 →
    ∃ V : Matrix (Fin 2 × Fin 2) (Fin 4) ℂ,
      V.conjTranspose * V = 2 • (1 : Matrix (Fin 4) (Fin 4) ℂ) ∧
      V * V.conjTranspose = 2 • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) ∧
      partialTransposeA (bellMixture p) * V =
        V * Matrix.diagonal (fun b => (1/2 : ℂ) - (p b : ℂ))
