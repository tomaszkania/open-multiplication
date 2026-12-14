module

public import OpenMultiplication.Topology
public import OpenMultiplication.Stable
public import OpenMultiplication.Prelim
public import Mathlib.Analysis.CStarAlgebra.Unitization

@[expose] public section

/-!
# Matrix units and the rôle of the identity

The two rank-one operators in Corollary 4.2 obstruct reversibility in the
compacts, their unitisation and the full algebra of bounded operators.
Proposition 2.1 applies to the latter two unital algebras.
-/

open InnerProductSpace
open scoped InnerProductSpace lp

namespace OpenMultiplication

/-- Embedding a non-reversible algebra in its unitisation rules out openness
of multiplication in the latter. -/
theorem not_open_unitization {J : Type*} [NonUnitalCStarAlgebra J]
    (h : ¬Reversible J) : ¬OpenMul (Unitization ℂ J) := by
  intro hop
  have hr := reversible_of_zero_open (A := Unitization ℂ J) (fun a b _ => hop a b)
  apply h
  intro x y hxy
  apply Unitization.inr_injective (R := ℂ)
  rw [Unitization.inr_mul, Unitization.inr_zero]
  apply hr
  rw [← Unitization.inr_mul, hxy, Unitization.inr_zero]

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The matrix units E₁₁, E₂₁ from any two members of an orthonormal family. -/
theorem rankOne_asymmetry {e : ι → H} (he : Orthonormal ℂ e) {i j : ι} (hij : i ≠ j) :
    rankOne ℂ (e i) (e i) * rankOne ℂ (e j) (e i) = 0 ∧
    rankOne ℂ (e j) (e i) * rankOne ℂ (e i) (e i) ≠ 0 := by
  constructor
  · rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne, he.inner_eq_zero hij, zero_smul]
  · rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne]
    exact smul_ne_zero (inner_self_ne_zero.mpr (he.ne_zero i))
      (rankOne_ne_zero (he.ne_zero j) (he.ne_zero i))

variable [CompleteSpace H]

/-- The full operator algebra fails to have open multiplication as soon
as the Hilbert space admits two orthonormal vectors. -/
theorem not_open_operators [Nontrivial ι] {e : ι → H} (he : Orthonormal ℂ e) :
    ¬OpenMul (H →L[ℂ] H) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let : Nontrivial H := nontrivial_of_ne _ _ (he.ne_zero i)
  intro hop
  have hr := reversible_of_zero_open (A := H →L[ℂ] H) (fun a b _ => hop a b)
  obtain ⟨h₁, h₂⟩ := rankOne_asymmetry he hij
  exact h₂ (hr _ _ h₁)

/-- In particular, multiplication fails to be open in the 2-by-2 matrices
acting on the complex Euclidean plane. -/
theorem not_open_operators_plane :
    ¬OpenMul (EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) :=
  not_open_operators (EuclideanSpace.orthonormal_single (ι := Fin 2) (𝕜 := ℂ))

/-- The bounded operators on the Hilbert space of square-summable sequences. -/
theorem not_open_operators_l2 : ¬OpenMul (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :=
  not_open_operators (HilbertBasis.ofRepr (ι := ℕ)
    (LinearIsometryEquiv.refl ℂ ℓ²(ℕ, ℂ))).orthonormal

theorem l2_infiniteDimensional : ¬FiniteDimensional ℂ ℓ²(ℕ, ℂ) := by
  intro hi
  let b : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := .ofRepr (LinearIsometryEquiv.refl ℂ _)
  have : Finite ℕ := b.orthonormal.linearIndependent.finite
  exact not_finite ℕ

/-- The non-unital algebra from Corollary 4.2 acquires a multiplication
which is not open when one adjoins a unit. -/
theorem not_open_unitization_compacts_l2 :
    ¬OpenMul (Unitization ℂ (compacts ℓ²(ℕ, ℂ))) :=
  compacts_unitization_not_open l2_infiniteDimensional

/-- The short exact sequence of Banach algebras for the unitisation.
The first arrow is an isometry, hence a closed embedding. The second
is an open continuous surjection. -/
theorem exact_unitization (J : Type*) [NonUnitalCStarAlgebra J] :
    Isometry (Unitization.inrNonUnitalAlgHom ℂ J) ∧
    Function.Exact (Unitization.inrNonUnitalAlgHom ℂ J) (Unitization.fstHom ℂ J) ∧
    Function.Surjective (Unitization.fstHom ℂ J) ∧
    Continuous (Unitization.fstHom ℂ J) ∧ IsOpenMap (Unitization.fstHom ℂ J) := by
  have hs : Function.Surjective (Unitization.fstHom ℂ J) :=
    fun z => ⟨Unitization.inl z, rfl⟩
  have hc : Continuous (Unitization.fstHom ℂ J) := Unitization.continuous_fst
  refine ⟨Unitization.isometry_inr, ?_, hs, hc, ?_⟩
  · intro y
    constructor
    · intro hy
      exact ⟨y.snd, Unitization.ext hy.symm rfl⟩
    · rintro ⟨x, rfl⟩
      rfl
  · let f : Unitization ℂ J →L[ℂ] ℂ := ⟨(Unitization.fstHom ℂ J).toLinearMap, hc⟩
    exact f.isOpenMap hs

/-- Corollary 4.2, extensions. Both ends are uniformly open, while
multiplication in the middle algebra fails even ordinary openness. -/
theorem extension_counterexample (h : ¬FiniteDimensional ℂ H) :
    ∃ (i : compacts H →ₙₐ[ℂ] Unitization ℂ (compacts H))
      (q : Unitization ℂ (compacts H) →ₐ[ℂ] ℂ),
      Isometry i ∧ Function.Exact i q ∧ Function.Surjective q ∧
      Continuous q ∧ IsOpenMap q ∧ UniformMul (compacts H) ∧
      UniformMul ℂ ∧ ¬OpenMul (Unitization ℂ (compacts H)) := by
  obtain ⟨hi, he, hs, hc, ho⟩ := exact_unitization (compacts H)
  exact ⟨_, _, hi, he, hs, hc, ho, uniformMul_compacts h,
    sharpMul_complex.uniformMul, compacts_unitization_not_open h⟩

/-- The concrete Hilbert space in the paper. -/
theorem compacts_l2 :
    SharpMul (compacts ℓ²(ℕ, ℂ)) ∧
    ¬OpenMul (Unitization ℂ (compacts ℓ²(ℕ, ℂ))) ∧
    ¬OpenMul (ℓ²(ℕ, ℂ) →L[ℂ] ℓ²(ℕ, ℂ)) :=
  ⟨sharpMul_compacts l2_infiniteDimensional, not_open_unitization_compacts_l2,
    not_open_operators_l2⟩

end OpenMultiplication
