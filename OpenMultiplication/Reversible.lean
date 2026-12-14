module

public import OpenMultiplication.Defs
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Reversibility in a unital complex C⋆-algebra (Theorem E(i))

We give a norm proof using only continuous functional calculus.  Split a selfadjoint
element into its positive and negative parts.  Reversibility makes their commutators
with any fixed element star-orthogonal.  Their difference therefore has norm the
maximum of the two norms.  Translating each part by a scalar halves the original
norm bound without changing the commutator.  Iteration forces the commutator to vanish.
-/

namespace OpenMultiplication

variable {A : Type*} [CStarAlgebra A]

/-- When `u * v = 0` and `v` is selfadjoint, the commutators with a fixed
  element are star-orthogonal in a reversible algebra. -/
private theorem ortho_commutators (hr : Reversible A) {u v : A}
    (hv : IsSelfAdjoint v) (huv : u * v = 0) (b : A) :
    IsStarOrtho (u * b - b * u) (v * b - b * v) := by
  have mid (z : A) : u * (z * v) = 0 :=
    hr _ _ (by rw [mul_assoc, hr _ _ huv, mul_zero])
  have kill (z : A) : (u * b - b * u) * (z * v) = 0 := by
    rw [sub_mul, mul_assoc u b, ← mul_assoc b z v, mid, mul_assoc b u, mid, mul_zero, sub_zero]
  have killv : (u * b - b * u) * v = 0 := by simpa using kill 1
  have h : (u * b - b * u) * star (v * b - b * v) = 0 := by
    rw [star_sub, star_mul, star_mul, hv.star_eq, mul_sub, kill, ← mul_assoc,
      killv, zero_mul, sub_zero]
  exact ⟨h, hr _ _ h⟩

/-- A real continuous function with values between zero and the norm of the
argument yields an element at distance at most half that norm from a scalar. -/
private theorem centered_norm {a : A} (ha : IsSelfAdjoint a) (f : ℝ → ℝ)
    (hf : Continuous f) (h : ∀ t, 0 ≤ f t ∧ f t ≤ |t|) :
    ‖cfc f a - algebraMap ℝ A (‖a‖ / 2)‖ ≤ ‖a‖ / 2 := by
  rw [← cfc_const (‖a‖ / 2) a ha,
    ← cfc_sub f (fun _ => ‖a‖ / 2) a hf.continuousOn continuousOn_const]
  apply norm_cfc_le (div_nonneg (norm_nonneg a) (by norm_num))
  intro t ht
  have ht' := IsometricContinuousFunctionalCalculus.norm_spectrum_le a ht ha
  rw [Real.norm_eq_abs] at ht'
  rw [Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [(h t).1], by linarith [(h t).2]⟩

private theorem bisect {a : A} (ha : IsSelfAdjoint a) :
    ∃ u v : A, IsSelfAdjoint u ∧ IsSelfAdjoint v ∧ u * v = 0 ∧
      u - v = a ∧ ‖u - algebraMap ℝ A (‖a‖ / 2)‖ ≤ ‖a‖ / 2 ∧
      ‖v - algebraMap ℝ A (‖a‖ / 2)‖ ≤ ‖a‖ / 2 := by
  let f (t : ℝ) := max t 0
  let g (t : ℝ) := max (-t) 0
  have hf : Continuous f := continuous_id.max continuous_const
  have hg : Continuous g := continuous_id.neg.max continuous_const
  have hfg : (fun t => f t * g t) = fun _ => 0 := by
    funext t
    rcases le_total t 0 with ht | ht
    · simp [f, max_eq_right ht]
    · simp [g, max_eq_right (neg_nonpos.mpr ht)]
  have hsub : (fun t => f t - g t) = fun t => t := by
    funext t
    rcases le_total t 0 with ht | ht
    · simp [f, g, max_eq_right ht, max_eq_left (neg_nonneg.mpr ht)]
    · simp [f, g, max_eq_left ht, max_eq_right (neg_nonpos.mpr ht)]
  refine ⟨cfc f a, cfc g a, cfc_predicate f a, cfc_predicate g a, ?_, ?_, ?_, ?_⟩
  · rw [← cfc_mul f g a hf.continuousOn hg.continuousOn, hfg, cfc_const_zero]
  · rw [← cfc_sub f g a hf.continuousOn hg.continuousOn, hsub, cfc_id' ℝ a ha]
  · apply centered_norm ha f hf
    exact fun t => ⟨le_max_right _ _, max_le (le_abs_self t) (abs_nonneg t)⟩
  · apply centered_norm ha g hg
    exact fun t => ⟨le_max_right _ _, max_le (neg_le_abs t) (abs_nonneg t)⟩

private theorem commutator_bound (hr : Reversible A) (b : A) (n : ℕ)
    (a : A) (ha : IsSelfAdjoint a) :
    ‖a * b - b * a‖ ≤ (1 / 2 : ℝ) ^ n * (2 * ‖a‖ * ‖b‖) := by
  induction n generalizing a with
  | zero =>
    rw [pow_zero, one_mul]
    exact (norm_sub_le _ _).trans (by linarith [norm_mul_le a b, norm_mul_le b a])
  | succ n ih =>
    obtain ⟨u, v, hu, hv, huv, hsub, hu', hv'⟩ := bisect ha
    have step (x : A) (hx : IsSelfAdjoint x)
        (hx' : ‖x - algebraMap ℝ A (‖a‖ / 2)‖ ≤ ‖a‖ / 2) :
        ‖x * b - b * x‖ ≤ (1 / 2 : ℝ) ^ (n + 1) * (2 * ‖a‖ * ‖b‖) := by
      have h := ih _ (hx.sub ((IsSelfAdjoint.all (‖a‖ / 2)).algebraMap A))
      rw [sub_mul, mul_sub, Algebra.commutes, sub_sub_sub_cancel_right] at h
      refine h.trans ?_
      calc
        _ ≤ (1 / 2 : ℝ) ^ n * (2 * (‖a‖ / 2) * ‖b‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx' (by norm_num))
              (norm_nonneg _)) (pow_nonneg (by norm_num) _)
        _ = _ := by rw [pow_succ]; ring
    have hsplit : a * b - b * a = (u * b - b * u) - (v * b - b * v) := by
      rw [← hsub, sub_mul, mul_sub, sub_sub_sub_comm]
    rw [hsplit, (ortho_commutators hr hv huv b).norm_sub]
    exact max_le (step u hu hu') (step v hv hv')

theorem selfAdjoint_central_of_reversible (hr : Reversible A) (a b : A)
    (ha : IsSelfAdjoint a) : a * b = b * a := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)).mul_const
      (2 * ‖a‖ * ‖b‖)
  rw [zero_mul] at ht
  exact sub_eq_zero.mp <| norm_le_zero_iff.mp <|
    ge_of_tendsto ht (Filter.Eventually.of_forall fun n => commutator_bound hr b n a ha)

/-- Theorem E(i). A unital complex C⋆-algebra is reversible precisely when
it is commutative. -/
theorem reversible_iff_commutes : Reversible A ↔ Commutes A := by
  constructor
  · intro hr a b
    have hr₁ := selfAdjoint_central_of_reversible hr (realPart a : A) b (realPart a).2
    have hr₂ := selfAdjoint_central_of_reversible hr (imaginaryPart a : A) b (imaginaryPart a).2
    rw [← realPart_add_I_smul_imaginaryPart a, add_mul, mul_add, smul_mul_assoc,
      mul_smul_comm, hr₁, hr₂]
  · intro hc a b hab
    exact (hc b a).trans hab

end OpenMultiplication
