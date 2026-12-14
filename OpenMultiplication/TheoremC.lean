module

public import OpenMultiplication.Prelim
public import OpenMultiplication.Scalar
public import OpenMultiplication.Spectral
public import OpenMultiplication.Topology

@[expose] public section

/-! # The uniform scalar-product theorem, including sharpness -/

open WeakDual

namespace OpenMultiplication

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]

/-- Theorem C. The range of the Gelfand transform is automatically a unital
subalgebra. Closedness and separation make it a uniform algebra. -/
theorem theoremC {ρ : ℝ} (hr : 0 < ρ) (h : ScalarOpen A ρ) :
    Commutes A ∧
    Topology.IsClosedEmbedding (gelfandTransform ℂ A) ∧
    (gelfandTransform ℂ A).range.SeparatesPoints ∧
    ∀ z : A, ‖gelfandTransform ℂ A z‖ ≤ ‖z‖ ∧
      ‖z‖ ≤ 1 / (4 * ρ) * ‖gelfandTransform ℂ A z‖ := by
  have h0 := h.zero_open hr
  have hb := spectral_bound ρ hr h (dense_of_zero_open h0) (reversible_of_zero_open h0)
  exact ⟨commutes_of_spectral_bound _ hb,
    gelfand_closedEmbedding_of_spectral_bound _ (by positivity) hb,
    gelfand_separates A, gelfand_bounds_of_spectral_bound _ hb⟩

omit [CompleteSpace A] [NormOneClass A] in
theorem UniformMul.scalarOpen (h : UniformMul A) :
    ∃ ρ : ℝ, 0 < ρ ∧ ScalarOpen A ρ := by
  obtain ⟨ρ, hr, hp⟩ := h (1/2) (by norm_num)
  exact ⟨ρ, hr, fun a b _ c => hp a b c⟩

theorem UniformMul.commutes (h : UniformMul A) : Commutes A := by
  obtain ⟨_, hr, hs⟩ := h.scalarOpen
  exact (theoremC hr hs).1

/-- A universal coefficient already has to work on ℂ. -/
theorem theoremC_best (K : ℝ)
    (h : ∀ ρ : ℝ, 0 < ρ → ScalarOpen ℂ ρ →
      ∀ z : ℂ, ‖z‖ ≤ K / ρ * ‖gelfandTransform ℂ ℂ z‖) : 1/4 ≤ K := by
  have he := h (1/4) (by norm_num) complex_quarter 1
  norm_num [map_one] at he
  linarith

end OpenMultiplication
