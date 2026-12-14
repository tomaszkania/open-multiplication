module

public import OpenMultiplication.Finite
public import OpenMultiplication.Truncated

@[expose] public section

/-!
# Finite-dimensional classification

The decomposition forces commutativity, which allows the sufficiency
argument for open multiplication to be applied in the given norm.
-/

open Polynomial
namespace OpenMultiplication
universe u

variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]

theorem generator_of_product {ι : Type*} [Finite ι] (n : ι → ℕ)
    (e : A ≃ₐ[ℂ] ((i : ι) → ℂ[X] ⧸ Ideal.span {(X : ℂ[X])^(n i)})) :
    ∃ t : A, Function.Surjective (aeval (R := ℂ) t) := by
  change A ≃ₐ[ℂ] ((i : ι) → AdjoinRoot ((X : ℂ[X])^(n i))) at e
  obtain ⟨t,ht⟩ := truncatedProduct_generator n
  refine ⟨e.symm t, fun x => ?_⟩
  obtain ⟨p,hp⟩ := ht (e x)
  exact ⟨p, by rw [aeval_algHom_apply, hp, e.symm_apply_apply]⟩

/-- Lemma 6.1, the single-generator assertion. -/
theorem generator_of_nilpotent_jacobson [NormOneClass A] [CompleteSpace A]
    [FiniteDimensional ℂ (A ⧸ Ring.jacobson A)] (hop : OpenMul A)
    (hnil : IsNilpotent (Ring.jacobson A)) :
    ∃ t : A, Function.Surjective (aeval (R := ℂ) t) := by
  obtain ⟨ι, _, n, _, ⟨e⟩⟩ := finite_decomposition hop hnil
  exact generator_of_product n e

/-- Corollary 6.2. The original algebra need not be assumed commutative. -/
theorem finite_classification [NormOneClass A] [FiniteDimensional ℂ A] :
    OpenMul A ↔ ∃ (ι : Type u) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 0 < n i) ∧
      Nonempty (A ≃ₐ[ℂ] ((i : ι) → ℂ[X] ⧸ Ideal.span {(X : ℂ[X])^(n i)})) := by
  let _ := FiniteDimensional.completeSpace ℂ A
  refine ⟨finite_dimensional_decomposition, ?_⟩
  rintro ⟨ι, _, n, -, ⟨e⟩⟩
  exact openMul_of_truncatedProduct n e

/-- Equivalently, a finite-dimensional algebra has open multiplication
exactly when it is generated as a unital complex algebra by one element. -/
theorem finite_open_iff_generator [NormOneClass A] [FiniteDimensional ℂ A] :
    OpenMul A ↔ ∃ t : A, Function.Surjective (aeval (R := ℂ) t) := by
  constructor
  · intro hop
    obtain ⟨ι, _, n, _, ⟨e⟩⟩ := finite_classification.mp hop
    exact generator_of_product n e
  · rintro ⟨t, ht⟩
    have hc : Commutes A := by
      intro a b
      obtain ⟨p, rfl⟩ := ht a
      obtain ⟨q, rfl⟩ := ht b
      exact (Commute.all p q).map (aeval t)
    let _ : NormedCommRing A := ⟨hc⟩
    exact openMul_of_generator t ht

end OpenMultiplication
