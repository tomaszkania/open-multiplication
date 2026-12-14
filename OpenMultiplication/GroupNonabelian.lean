module

public import OpenMultiplication.Radical
public import OpenMultiplication.GroupUniform

@[expose] public section

/-!
# Theorem B via the Jacobson radical

In a group algebra, a point mass congruent to the identity modulo the radical
must be the identity. For a finite-order group element this follows by factoring
the geometric sum. For an infinite-order element, the binomial expansion and the
finite-support norm identity give a lower bound contradicting the spectral radius
formula. Theorem F now applies to the commutators of point masses.
-/

namespace OpenMultiplication

section
variable {A : Type*} [Ring A]

/-- Lift a unit across an element of the radical in a directly finite ring. -/
private theorem unit_mod_radical (hfin : DirectlyFinite A)
    {a b : A} (ha : IsUnit a) (hba : b - a ∈ Ring.jacobson A) : IsUnit b := by
  obtain ⟨u, hau, hua⟩ := isUnit_iff_exists.mp ha
  have hm := (Ring.jacobson A).mul_mem_left u hba
  rw [mul_sub, hua, ← Ideal.jacobson_bot] at hm
  obtain ⟨z, hz⟩ := Ideal.exists_mul_sub_mem_of_sub_one_mem_jacobson _ hm
  rw [Ideal.mem_bot, sub_eq_zero, ← mul_assoc] at hz
  exact isUnit_iff_exists.mpr ⟨z*u, hfin _ _ hz, hz⟩

end

variable {G A : Type*} [Group G] [NormedRing A] [NormedAlgebra ℂ A]

private theorem finite_order_radical (hfin : DirectlyFinite A)
    (u : A) (hu : u - 1 ∈ Ring.jacobson A) {m : ℕ} (hm : 0 < m) (hm' : u ^ m = 1) :
    u = 1 := by
  have hpow (i : ℕ) : u^i - 1 ∈ Ring.jacobson A := by
    rw [← geom_sum_mul]
    exact (Ring.jacobson A).mul_mem_left _ hu
  have hsum : ∑ i ∈ Finset.range m, (u^i - 1) ∈ Ring.jacobson A :=
    (Ring.jacobson A).sum_mem fun i _ => hpow i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hsum
  have hmA : IsUnit (m : A) := by
    rw [← map_natCast (algebraMap ℂ A)]
    exact (isUnit_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hm.ne')).map _
  have hunit := unit_mod_radical hfin hmA hsum
  apply sub_eq_zero.mp
  apply hunit.mul_left_cancel
  rw [geom_sum_mul, hm', sub_self, mul_zero]

variable [CompleteSpace A]

/-- In a directly finite complex Banach algebra, a radical element has
quasinilpotent powers, by Gelfand's formula. -/
theorem gelfandRadius_nonpos_of_jacobson [Nontrivial A]
    (hfin : DirectlyFinite A) {a : A} (ha : a ∈ Ring.jacobson A) :
    gelfandRadius a ≤ 0 := by
  obtain ⟨z, hz, he⟩ := spectrum.exists_nnNorm_eq_spectralRadius a
  have hz0 : z = 0 := by
    by_contra hn
    have hu := (isUnit_iff_ne_zero.mpr hn).map (algebraMap ℂ A)
    apply spectrum.mem_iff.mp hz
    apply unit_mod_radical hfin hu
    rw [sub_right_comm, sub_self, zero_sub]
    exact (Ring.jacobson A).neg_mem ha
  rw [hz0, nnNorm_zero, ENNReal.coe_zero, spectrum.spectralRadius_eq_gelfandRadius] at he
  exact ENNReal.ofReal_eq_zero.mp he.symm

namespace PointMasses

variable (d : PointMasses G A)

omit [CompleteSpace A] in
/-- Reindex the finite-support norm identity along an injection from the naturals. -/
theorem norm_sum_injective {f : ℕ → G} (hf : Function.Injective f)
    (s : Finset ℕ) (c : ℕ → ℂ) :
    ‖∑ i ∈ s, c i • d.δ (f i)‖ = ∑ i ∈ s, ‖c i‖ := by
  classical
  have ht := d.norm_sum (s.image f) (fun g => c (Function.invFun f g))
  rw [Finset.sum_image hf.injOn, Finset.sum_image hf.injOn] at ht
  simpa only [Function.leftInverse_invFun hf _] using ht

omit [CompleteSpace A] in
/-- For an infinite-order element the norm of every power of the difference
from the identity is at least one, just from the coefficient at the identity. -/
theorem one_le_norm_sub_one_pow {k : G} (hk : ¬ IsOfFinOrder k) (n : ℕ) :
    1 ≤ ‖(d.δ k - 1) ^ n‖ := by
  let c (i : ℕ) : ℂ := (n.choose i : ℂ) * (-1)^(n-i)
  have he : (d.δ k - 1) ^ n = ∑ i ∈ Finset.range (n+1), c i • d.δ (k^i) := by
    rw [sub_eq_add_neg, (Commute.one_right _).neg_right.add_pow]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold c
    rw [map_pow, Algebra.smul_def, map_mul, map_natCast, map_pow, map_neg, map_one,
      ← (Nat.cast_commute _ _).eq, mul_assoc]
    rw [((Commute.one_right _).neg_right.pow_right _).eq]
  rw [he, d.norm_sum_injective (injective_pow_iff_not_isOfFinOrder.mpr hk)]
  have h0 : ‖c 0‖ = 1 := by simp [c, norm_pow]
  exact h0.ge.trans (Finset.single_le_sum (f := fun i => ‖c i‖)
    (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.succ_pos n)))

/-- No nonidentity point mass can differ from 1 by a radical element. -/
theorem eq_one_of_mem_jacobson (hfin : DirectlyFinite A)
    {k : G} (hk : d.δ k - 1 ∈ Ring.jacobson A) : k = 1 := by
  by_cases hord : IsOfFinOrder k
  · obtain ⟨m, hm, hkm⟩ := isOfFinOrder_iff_pow_eq_one.mp hord
    apply d.injective
    rw [map_one]
    exact finite_order_radical hfin _ hk hm (by rw [← map_pow, hkm, map_one])
  · have : Nontrivial A := ⟨1, 0, by
      intro he
      have h := d.norm_delta 1
      rw [map_one, he, norm_zero] at h
      exact zero_ne_one h⟩
    have hg : 1 ≤ gelfandRadius (d.δ k - 1) :=
      ge_of_tendsto (tendsto_gelfandRadius _) <| Filter.Eventually.of_forall fun n =>
        Real.one_le_rpow (d.one_le_norm_sub_one_pow hord n) (by positivity)
    exact (not_le_of_gt zero_lt_one (hg.trans (gelfandRadius_nonpos_of_jacobson hfin hk))).elim

variable [NormOneClass A]
include d

/-- Open multiplication makes any group of point masses Abelian. -/
theorem commutes_of_open (h : OpenMul A) : Commutes G := by
  intro x y
  have hm := commutator_mem_jacobson h (d.δ x) (d.δ y)
  rw [← map_mul, ← map_mul] at hm
  have hdiff := (Ring.jacobson A).mul_mem_left (d.δ ((y*x)⁻¹)) hm
  rw [mul_sub, ← map_mul, ← map_mul, inv_mul_cancel, map_one] at hdiff
  have hfin : DirectlyFinite A :=
    directlyFinite_of_dense (dense_of_zero_open (fun a b _ => h a b))
  exact (inv_mul_eq_one.mp (d.eq_one_of_mem_jacobson hfin hdiff)).symm

end PointMasses

/-- Theorem B. Only the finite-support point-mass identities are required. -/
theorem theoremB [NormOneClass A] (d : PointMasses G A) (hn : ¬ Commutes G) :
    ¬ OpenMul A := fun h => hn (d.commutes_of_open h)

end OpenMultiplication
