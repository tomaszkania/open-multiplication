module

public import OpenMultiplication.Defs
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.CStarAlgebra.GelfandDuality

@[expose] public section

/-!
The spectral part of Theorem C. Boundedness of every similarity orbit implies
commutativity by Liouville's theorem. For a spectral norm estimate this gives
the same estimate for the inverse of the Gelfand transform on its range.
-/

open NormedSpace WeakDual

namespace OpenMultiplication

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- Boundedness of every similarity orbit forces commutativity. -/
theorem commutes_of_bounded_conjugates
    (h : ∀ a : A, ∃ M : ℝ, ∀ u : Aˣ, ‖(u : A) * a * ↑u⁻¹‖ ≤ M) :
    Commutes A := by
  let _ : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  intro b a
  obtain ⟨M, hM⟩ := h a
  let f : ℂ → A := fun z => exp (z • b) * a * exp (z • (-b))
  have hd : Differentiable ℂ f :=
    ((differentiable_exp_smul_const ℂ b).mul_const a).mul
      (differentiable_exp_smul_const ℂ (-b))
  have hb : Bornology.IsBounded (Set.range f) := by
    refine isBounded_iff_forall_norm_le.mpr ⟨M, ?_⟩
    rintro _ ⟨z, rfl⟩
    let u : Aˣ :=
      ⟨exp (z • b), exp (-(z • b)), by
        rw [← exp_add_of_commute (Commute.refl _).neg_right, add_neg_cancel, exp_zero], by
        rw [← exp_add_of_commute (Commute.refl _).neg_left, neg_add_cancel, exp_zero]⟩
    simp only [f, smul_neg]
    exact hM u
  have hc : f = fun _ => a := by
    funext z
    simpa [f] using hd.apply_eq_apply_of_bounded hb z 0
  have hder : HasDerivAt f (b * a - a * b) 0 := by
    have d := ((hasDerivAt_exp_smul_const b (0 : ℂ)).mul_const a).mul
      (hasDerivAt_exp_smul_const (-b) (0 : ℂ))
    simpa only [zero_smul, exp_zero, one_mul, mul_one, mul_neg, sub_eq_add_neg] using! d
  rw [hc] at hder
  exact sub_eq_zero.mp (hder.unique (hasDerivAt_const (0 : ℂ) a))

/-- The uniform spectral bound used in Theorem C forces commutativity. -/
theorem commutes_of_spectral_bound
    (C : ℝ) (h : ∀ a : A, ‖a‖ ≤ C * (spectralRadius ℂ a).toReal) : Commutes A := by
  apply commutes_of_bounded_conjugates
  intro a
  refine ⟨C * (spectralRadius ℂ a).toReal, fun u => ?_⟩
  apply (h _).trans
  simp only [spectralRadius_eq_of_unital, spectrum.units_conjugate, le_refl]

/-- The Gelfand transform has norm equal to the spectral radius once commutativity
has been deduced. -/
theorem gelfand_norm_of_commutes (hc : Commutes A) (a : A) :
    ‖gelfandTransform ℂ A a‖ = (spectralRadius ℂ a).toReal := by
  let _ : NormedCommRing A := ⟨hc⟩
  have he : spectralRadius ℂ (gelfandTransform ℂ A a) = spectralRadius ℂ a := by
    simp only [spectralRadius_eq_of_unital, spectrum.gelfandTransform_eq]
  rw [← he, IsStarNormal.spectralRadius_eq_nnNorm]
  rfl

/-- The norm inequalities in Theorem C, stated with the spectral bound as input. -/
theorem gelfand_bounds_of_spectral_bound
    (C : ℝ) (h : ∀ a : A, ‖a‖ ≤ C * (spectralRadius ℂ a).toReal) (a : A) :
    ‖gelfandTransform ℂ A a‖ ≤ ‖a‖ ∧ ‖a‖ ≤ C * ‖gelfandTransform ℂ A a‖ := by
  rw [gelfand_norm_of_commutes (commutes_of_spectral_bound C h)]
  exact ⟨ENNReal.toReal_mono ENNReal.coe_ne_top (spectralRadius_le_nnNorm a), h a⟩

/-- The claimed topological embedding onto a closed range. -/
theorem gelfand_closedEmbedding_of_spectral_bound
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ a : A, ‖a‖ ≤ C * (spectralRadius ℂ a).toReal) :
    Topology.IsClosedEmbedding (gelfandTransform ℂ A) := by
  have hl := gelfand_bounds_of_spectral_bound C h
  have h₁ : AntilipschitzWith ⟨C, hC⟩ (gelfandTransform ℂ A) :=
    AddMonoidHomClass.antilipschitz_of_bound _ fun a => (hl a).2
  have h₂ := AddMonoidHomClass.lipschitz_of_bound (gelfandTransform ℂ A) 1
    fun a => by simpa only [one_mul] using (hl a).1
  exact h₁.isClosedEmbedding h₂.uniformContinuous

/-- The subalgebra given by the Gelfand transform separates characters. -/
theorem gelfand_separates (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] :
    (gelfandTransform ℂ A).range.SeparatesPoints := by
  intro φ ψ
  contrapose!
  exact fun h => Subtype.ext (ContinuousLinearMap.ext fun a =>
    h (gelfandTransform ℂ A a) ⟨gelfandTransform ℂ A a, ⟨a, rfl⟩, rfl⟩)

end OpenMultiplication
