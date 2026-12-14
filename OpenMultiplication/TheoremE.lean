module

public import OpenMultiplication.Functions
public import OpenMultiplication.Operators

@[expose] public section

/-! # The merged C⋆-algebra theorem

The first two assertions use the unital type class. The last allows a
non-unital algebra and takes the finite-matrix description of stability.
-/

namespace OpenMultiplication

universe u

/-- Theorem E(i). -/
theorem theoremEi {A : Type u} [CStarAlgebra A] :
    Reversible A ↔ Commutes A := reversible_iff_commutes

/-- Theorem E as a single statement. The two quantifiers distinguish
the unital and possibly non-unital situations. The exact optimality
statement is also included in theoremEiii. -/
theorem theoremE :
    (∀ (A : Type u) [CStarAlgebra A],
      (Reversible A ↔ Commutes A) ∧ (OpenMul A ↔ UniformMul A) ∧
        (OpenMul A ↔ HasDimOneModel A)) ∧
    (∀ (A : Type u) [NonUnitalCStarAlgebra A], MatrixStable A →
      SharpMul A ∧ UniformMul A ∧
        (Nontrivial A → ∀ r s δ : ℝ, 0 < r → 0 < s →
          (∀ c : A, ‖c‖ < δ → Factors 0 0 c r s) → δ ≤ r * s)) :=
  ⟨fun _ _ => ⟨theoremEi, theoremEii⟩, fun _ _ h => theoremEiii h⟩

end OpenMultiplication
