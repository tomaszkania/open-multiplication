import OpenMultiplication

/-!
# Using the results

These are small applications of the public interface. Run with
`lake env lean Examples.lean` from the directory containing the Lake file.
-/

open OpenMultiplication
open scoped lp

-- The two formulations of openness agree for ordinary convolution.
example : ¬ IsOpenMap (fun p : GroupL1 (Multiplicative ℤ) × GroupL1 (Multiplicative ℤ) =>
    p.1 * p.2) :=
  fun h => GroupL1.integers_not_open (openMul_iff_isOpenMap.mpr h)

example (G : Type*) [CommGroup G] [Finite G] : UniformMul (GroupL1 G) :=
  (GroupL1.theoremD G).mpr ⟨inferInstance, mul_comm⟩

-- The merged Theorem E includes the concrete radius at arbitrary centres.
example {A : Type*} [NonUnitalCStarAlgebra A] (hA : MatrixStable A)
    (a b c : A) (r s : ℝ) (hr : 0 < r) (hs : 0 < s) (hc : ‖c - a*b‖ < r*s) :
    ∃ x y : A, ‖x - a‖ < r ∧ ‖y - b‖ < s ∧ x*y = c :=
  (theoremE.2 A hA).1 a b c r s hr hs hc

-- For compact operators no stability witness needs to be supplied.
example : UniformMul (compacts ℓ²(ℕ, ℂ)) ∧
    ¬ OpenMul (Unitization ℂ (compacts ℓ²(ℕ, ℂ))) :=
  ⟨uniformMul_compacts l2_infiniteDimensional, not_open_unitization_compacts_l2⟩

example {A : Type*} [CStarAlgebra A]
    (h : IsOpenMap (fun p : A × A => p.1 * p.2)) : UniformMul A :=
  theoremEii.1.mp (openMul_iff_isOpenMap.mpr h)

example {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    [NormOneClass A] (h : OpenMul A) (φ : A →ₐ[ℂ] ℂ) (a b : A) :
    a * b - b * a ∈ Ring.jacobson A ∧
    ∀ n : ℕ, 0 < n → a*b - b*a ∈ closure (↑((RingHom.ker φ)^n) : Set A) :=
  ⟨(theoremF h).2.1 a b, (theoremG h φ).2 a b⟩

-- A regression test for the order of quantifiers in the revised Theorem A.
-- The same K works on every group in the chosen universe, for all phases.
open OpenMultiplication.GroupL1 in
example (a b : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖)) (hb : Summable (fun j => ‖b j‖))
    (c₀ : ℂ) (hn : c₀ ≠ 0) :
    ∃ K : ℕ, ∀ (G : Type*) [Group G] (t : G), ¬ IsOfFinOrder (Group.Abelianization.of t) →
      ∀ k : ℤ, K ≤ k.natAbs → ∀ c : ℂ, ‖c‖ = ‖c₀‖ → ∀ A B : GroupL1 G,
        A * B = c • (masses G).δ (t^k) →
        min ‖symbol a ha‖ ‖symbol b hb‖ ≤ max ‖A - wiener t a‖ ‖B - wiener t b‖ :=
  theoremA_quantitative a b ha hb (norm_pos_iff.mpr hn)

-- Equality is allowed in the fibre bound of the corrected appendix.
example (f : Circle → ℂ) (hf : Continuous f) (hn : ∀ z, f z ≠ 0)
    (h : ∀ z, ‖f z - 1‖ ≤ 1) : HasContinuousLog f :=
  hasContinuousLog_of_closed_disc (u := 1) hf hn (by simpa using h)
