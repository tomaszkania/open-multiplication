module

public import OpenMultiplication.Rows
public import OpenMultiplication.Prelim
public import Mathlib.Analysis.CStarAlgebra.Unitization
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Compact operators on a complex Hilbert space

Here compactness means `IsCompactOperator` in Mathlib.  Finite coordinate
projections converge uniformly on the compact closure of the image of the
unit ball.  Consequently every compact operator is a norm limit of finite
sums of rank-one rows.  We deduce closure under adjoints and realise the
row structure of the compact operators, without a separability hypothesis.
-/

noncomputable section

open Filter InnerProductSpace ContinuousLinearMap Topology

namespace OpenMultiplication

variable {ι H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

omit [CompleteSpace H] in
theorem compact_rankOne (x y : H) :
    IsCompactOperator (rankOne ℂ x y : H →L[ℂ] H) := by
  exact (isCompactOperator_of_locallyCompactSpace_dom (innerSL ℂ y)).clm_comp
    ((ContinuousLinearMap.id ℂ ℂ).smulRight x)

private def coordProj (b : HilbertBasis ι ℂ H) (s : Finset ι) : H →L[ℂ] H :=
  ∑ i ∈ s, rankOne ℂ (b i) (b i)

private theorem coordProj_isStarProjection (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    IsStarProjection (coordProj b s) := by
  constructor
  · unfold IsIdempotentElem coordProj
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single_of_mem i hi]
    · rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
        inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one, RCLike.ofReal_one, one_pow, one_smul]
    · intro j _ hji
      rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
        b.orthonormal.inner_eq_zero hji.symm, zero_smul]
  · unfold IsSelfAdjoint coordProj
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [star_eq_adjoint, adjoint_rankOne]

omit [CompleteSpace H] in
private theorem coordProj_compact (b : HilbertBasis ι ℂ H) (s : Finset ι) :
    IsCompactOperator (coordProj b s) := by
  classical
  unfold coordProj
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact isCompactOperator_zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (compact_rankOne (b i) (b i)).add ih

omit [CompleteSpace H] in
private theorem coordProj_tendsto (b : HilbertBasis ι ℂ H) (x : H) :
    Tendsto (fun s : Finset ι => coordProj b s x) atTop (𝓝 x) := by
  simp only [coordProj, _root_.sum_apply, rankOne_apply]
  have h := b.hasSum_repr x
  simp only [HilbertBasis.repr_apply_apply] at h
  exact h

private theorem coordProj_contracts (b : HilbertBasis ι ℂ H) (s : Finset ι) (x y : H) :
    dist (coordProj b s x) (coordProj b s y) ≤ dist x y := by
  rw [dist_eq_norm, ← map_sub, dist_eq_norm]
  exact ((coordProj b s).le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) (IsStarProjection.norm_le _ (coordProj_isStarProjection b s)))

/-- Finite coordinate projections converge in operator norm after composition
with a compact operator.  The finite net is taken in the image space. -/
private theorem coordProj_mul_tendsto (b : HilbertBasis ι ℂ H)
    (T : H →L[ℂ] H) (hT : IsCompactOperator T) :
    Tendsto (fun s : Finset ι => coordProj b s * T) atTop (𝓝 T) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hδ : 0 < ε / 4 := by linarith
  have hK := IsCompactOperator.isCompact_closure_image_closedBall (f := T.toLinearMap) hT 1
  obtain ⟨c, _, hc, hcov⟩ := hK.finite_cover_balls hδ
  have he : ∀ᶠ s in (atTop : Filter (Finset ι)), ∀ z ∈ c,
      dist (coordProj b s z) z < ε / 4 :=
    (eventually_all_finite hc).mpr fun z _ =>
      Metric.tendsto_nhds.mp (coordProj_tendsto b z) _ hδ
  filter_upwards [he] with s hs
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (b := 3 * (ε / 4)) ?_ (by linarith)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith)
  intro x hx
  have hmem : T x ∈ closure (T '' Metric.closedBall 0 1) :=
    subset_closure (Set.mem_image_of_mem T (by simpa [Metric.mem_closedBall] using hx.le))
  obtain ⟨z, hz, hz'⟩ := Set.mem_iUnion₂.mp (hcov hmem)
  have hz'' := Metric.mem_ball.mp hz'
  rw [_root_.sub_apply, mul_apply_eq_comp, ← dist_eq_norm]
  refine (dist_triangle4 _ (coordProj b s z) z _).trans ?_
  rw [dist_comm z (T x)]
  linarith [coordProj_contracts b s (T x) z, hs z hz]

/-- Compact operators on a Hilbert space are closed under adjoints. -/
theorem compact_adjoint (T : H →L[ℂ] H) (hT : IsCompactOperator T) :
    IsCompactOperator (star T : H →L[ℂ] H) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  apply isCompactOperator_of_tendsto (coordProj_mul_tendsto b T hT).star
  refine Eventually.of_forall fun s => ?_
  rw [star_mul, (coordProj_isStarProjection b s).isSelfAdjoint.star_eq]
  exact (coordProj_compact b s).clm_comp (star T)

/-- The non-unital star-subalgebra of compact operators on `H`. -/
def compacts (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    NonUnitalStarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {T | IsCompactOperator T}
  zero_mem' := isCompactOperator_zero
  add_mem' := fun {_ _} hf hg => IsCompactOperator.add hf hg
  mul_mem' := fun {_ g} hf _ => IsCompactOperator.comp_clm hf g
  smul_mem' := fun c {_} hf => IsCompactOperator.smul hf c
  star_mem' := fun {T} hT => compact_adjoint T hT

instance compacts_closed : IsClosed (compacts H : Set (H →L[ℂ] H)) :=
  isClosed_setOfPred_isCompactOperator

/-- A rank-one compact operator in a prescribed row. -/
def compactRow (b : HilbertBasis ι ℂ H) (i : ι) (x : H) : compacts H :=
  ⟨rankOne ℂ (b i) x, compact_rankOne _ _⟩

theorem compactRows_dense (b : HilbertBasis ι ℂ H) :
    DenseRange (fun L : List (ι × H) => (L.map fun t => compactRow b t.1 t.2).sum) := by
  rw [Metric.denseRange_iff]
  intro T ε hε
  obtain ⟨s, hs⟩ := (Metric.tendsto_nhds.mp
    (coordProj_mul_tendsto b T.val T.property) ε hε).exists
  refine ⟨s.toList.map fun i => (i, adjoint T.val (b i)), ?_⟩
  rw [Subtype.dist_eq, AddSubmonoidClass.coe_list_sum, List.map_map, List.map_map,
    Finset.sum_map_toList, dist_comm]
  unfold coordProj at hs
  simp only [Finset.sum_mul, ContinuousLinearMap.mul_def, rankOne_comp] at hs
  exact hs

/-- Rank-one rows form a dense system of rows in the compact operators. -/
def compactRows (b : HilbertBasis ι ℂ H) : Rows (compacts H) ι H where
  gen := compactRow b
  orth := by
    intro i j hij x y
    apply Subtype.ext
    change star (rankOne ℂ (b i) x) * rankOne ℂ (b j) y = 0
    rw [star_eq_adjoint, adjoint_rankOne, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
      b.orthonormal.inner_eq_zero hij, zero_smul]
  same := by
    intro i j x y
    apply Subtype.ext
    change star (rankOne ℂ (b i) x) * rankOne ℂ (b i) y =
      star (rankOne ℂ (b j) x) * rankOne ℂ (b j) y
    simp only [star_eq_adjoint, adjoint_rankOne, ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
      inner_self_eq_norm_sq_to_K, b.orthonormal.norm_eq_one]
  dense := compactRows_dense b

omit [CompleteSpace H] in
theorem infinite_index (b : HilbertBasis ι ℂ H) (h : ¬FiniteDimensional ℂ H) :
    Infinite ι := by
  constructor
  intro hi
  let : Fintype ι := Fintype.ofFinite ι
  exact h (Module.Finite.of_basis b.toOrthonormalBasis.toBasis)

/-- The matrix units with indices `(i,i)` and `(j,i)` violate reversibility. -/
theorem compacts_not_reversible (h : ¬FiniteDimensional ℂ H) :
    ¬ Reversible (compacts H) := by
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
  have : Infinite ι := infinite_index b h
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  let p := compactRow b i (b i)
  let q := compactRow b j (b i)
  have hpq : p * q = 0 := by
    apply Subtype.ext
    change rankOne ℂ (b i) (b i) * rankOne ℂ (b j) (b i) = 0
    rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne,
      b.orthonormal.inner_eq_zero hij, zero_smul]
  have hqp : q * p = q := by
    apply Subtype.ext
    change rankOne ℂ (b j) (b i) * rankOne ℂ (b i) (b i) = rankOne ℂ (b j) (b i)
    rw [ContinuousLinearMap.mul_def, rankOne_comp_rankOne, inner_self_eq_norm_sq_to_K,
      b.orthonormal.norm_eq_one, RCLike.ofReal_one, one_pow, one_smul]
  intro hr
  have hq : q = 0 := hqp.symm.trans (hr _ _ hpq)
  exact rankOne_ne_zero (𝕜 := ℂ) (b.orthonormal.ne_zero j)
    (b.orthonormal.ne_zero i) (congrArg Subtype.val hq)

/-- The obstruction persists in any unital complex Banach algebra containing
an isomorphic copy of the compact operators, even as an algebra alone. -/
theorem not_open_of_contains_compacts {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormOneClass A] [CompleteSpace A] (h : ¬FiniteDimensional ℂ H)
    {F : Type*} [FunLike F (compacts H) A] [NonUnitalRingHomClass F (compacts H) A]
    (φ : F) (hφ : Function.Injective φ) : ¬ OpenMul A := by
  intro hopen
  have hr : Reversible A := reversible_of_zero_open fun a b _ => hopen a b
  apply compacts_not_reversible h
  intro a b hab
  apply hφ
  rw [map_mul, map_zero]
  exact hr _ _ (by rw [← map_mul, hab, map_zero])

/-- The minimal unitisation of the compact operators does not have open
multiplication on an infinite-dimensional complex Hilbert space. -/
theorem compacts_unitization_not_open (h : ¬FiniteDimensional ℂ H) :
    ¬ OpenMul (Unitization ℂ (compacts H)) :=
  not_open_of_contains_compacts h (Unitization.inrNonUnitalAlgHom ℂ (compacts H))
    Unitization.inr_injective

/-- Bounded operators on an infinite-dimensional complex Hilbert space do
not have open multiplication. -/
theorem boundedOperators_not_open (h : ¬FiniteDimensional ℂ H) :
    ¬ OpenMul (H →L[ℂ] H) := by
  have : Nontrivial H := by
    obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H
    have : Infinite ι := infinite_index b h
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact ⟨b i, 0, b.orthonormal.ne_zero i⟩
  exact not_open_of_contains_compacts h
    (NonUnitalStarSubalgebraClass.subtype (R := ℂ) (compacts H)) Subtype.val_injective

end OpenMultiplication
