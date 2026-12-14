module

public import OpenMultiplication.Defs
public import Mathlib.Analysis.CStarAlgebra.Classes

@[expose] public section

/-! A dense system of rows in a stabilisation. The row coefficients
need no additional structure. For example, take column indices and entries
in the coefficient algebra, or take vectors for rank-one operators. -/

namespace OpenMultiplication

structure Rows (A : Type*) [NonUnitalCStarAlgebra A] (ι : Type*) (D : Type*) where
  gen : ι → D → A
  orth : ∀ i j, i ≠ j → ∀ d e, star (gen i d) * gen j e = 0
  same : ∀ i j d e, star (gen i d) * gen i e = star (gen j d) * gen j e
  dense : DenseRange (fun L : List (ι × D) => (L.map fun t => gen t.1 t.2).sum)

end OpenMultiplication
