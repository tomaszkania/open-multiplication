module

public import OpenMultiplication.Convolution
public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Evaluation of Wiener series on a cyclic subgroup

All series are taken in the Banach algebra or the scalar field. A character
acts by a contraction on ℓ¹, so evaluation commutes with the series even when
the powers of the generator repeat.
-/

namespace OpenMultiplication.GroupL1

open scoped lp Classical

noncomputable section

variable {G : Type*} [Group G]

theorem weighted_norm (χ : G →* Circle) (x : ℓ¹(G, ℂ)) :
    HasSum (fun g => ‖x g * (χ g : ℂ)‖) ‖x‖ := by
  simpa only [norm_mul, Circle.norm_coe, mul_one] using Translation.hasSum_norm x

theorem weighted_summable (χ : G →* Circle) (x : ℓ¹(G, ℂ)) :
    Summable (fun g => x g * (χ g : ℂ)) := (weighted_norm χ x).summable.of_norm

def sumLinear (χ : G →* Circle) : ℓ¹(G, ℂ) →ₗ[ℂ] ℂ where
  toFun x := ∑' g, x g * (χ g : ℂ)
  map_add' x y := by
    simp only [lp.coeFn_add, Pi.add_apply, add_mul]
    exact (weighted_summable χ x).tsum_add (weighted_summable χ y)
  map_smul' c x := by
    simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
    exact (weighted_summable χ x).tsum_mul_left c

def sumContinuous (χ : G →* Circle) : ℓ¹(G, ℂ) →L[ℂ] ℂ :=
  (sumLinear χ).mkContinuous 1 fun x => by
    rw [one_mul]
    exact (norm_tsum_le_tsum_norm (weighted_norm χ x).summable).trans_eq
      (weighted_norm χ x).tsum_eq

/-- Evaluation at a character, realised as a continuous linear functional. -/
def fourierEval (χ : G →* Circle) : GroupL1 G →L[ℂ] ℂ :=
  (sumContinuous χ).comp (coeff G).toContinuousLinearEquiv.toContinuousLinearMap

theorem fourierEval_apply (χ : G →* Circle) (x : GroupL1 G) :
    fourierEval χ x = ∑' g, coeff G x g * (χ g : ℂ) := rfl

theorem norm_fourierEval_le (χ : G →* Circle) (x : GroupL1 G) : ‖fourierEval χ x‖ ≤ ‖x‖ := by
  rw [fourierEval_apply]
  exact (norm_tsum_le_tsum_norm (weighted_norm χ (coeff G x)).summable).trans_eq
    ((weighted_norm χ (coeff G x)).tsum_eq.trans ((coeff G).norm_map x))

theorem fourierEval_delta (χ : G →* Circle) (g : G) :
    fourierEval χ ((masses G).δ g) = (χ g : ℂ) := by
  rw [fourierEval_apply, coeff_delta, tsum_eq_single g]
  · rw [Translation.dirac, lp.single_apply_self, one_mul]
  · intro j hj
    rw [Translation.dirac, lp.single_apply_ne _ _ _ hj, zero_mul]

/-- The absolutely convergent Wiener series on the powers of t. -/
def wiener (t : G) (a : ℤ → ℂ) : GroupL1 G := ∑' j, a j • (masses G).δ (t^j)

theorem wiener_hasSum (t : G) (a : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖)) :
    HasSum (fun j => a j • (masses G).δ (t^j)) (wiener t a) := by
  have hn : Summable (fun j => ‖a j • (masses G).δ (t^j)‖) := by
    simpa only [norm_smul, (masses G).norm_delta, mul_one] using ha
  exact hn.of_norm.hasSum

theorem eval_wiener (t : G) (a : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖))
    (χ : G →* Circle) :
    (∑' g, coeff G (wiener t a) g * (χ g : ℂ)) = ∑' j, a j * (χ t : ℂ)^j := by
  rw [← fourierEval_apply]
  have hs := (wiener_hasSum t a ha).map (fourierEval χ) (fourierEval χ).continuous
  symm
  apply HasSum.tsum_eq
  exact hs.congr_fun fun j => by
    rw [Function.comp_apply, map_smul, smul_eq_mul, fourierEval_delta, map_zpow, Circle.coe_zpow]

theorem continuous_wiener (a : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖)) :
    Continuous (fun z : Circle => ∑' j, a j * (z : ℂ)^j) := by
  have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
  apply continuous_tsum (f := fun j (z : Circle) => a j * (z : ℂ)^j) _ ha
  · intro j z
    simp [norm_zpow, Circle.norm_coe, one_zpow]
  · intro j
    exact continuous_const.mul (hc.zpow₀ j fun z => Or.inl (Circle.coe_ne_zero z))

theorem fourierEval_delta_mul (χ : G →* Circle) (g : G) (y : GroupL1 G) :
    fourierEval χ ((masses G).δ g * y) = (χ g : ℂ) * fourierEval χ y := by
  let e := fourierEval χ
  have h₁ := ((hasSum_delta y).mul_left ((masses G).δ g)).map e e.continuous
  have h₂ := ((hasSum_delta y).map e e.continuous).mul_left (χ g : ℂ)
  refine HasSum.unique h₁ ?_
  refine h₂.congr_fun fun k => ?_
  unfold e
  rw [Function.comp_apply, Function.comp_apply, mul_smul_comm, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, ← map_mul, fourierEval_delta, fourierEval_delta,
    map_mul, Circle.coe_mul, mul_left_comm]

/-- Evaluation at a group character is multiplicative for convolution. -/
theorem fourierEval_mul (χ : G →* Circle) (x y : GroupL1 G) :
    fourierEval χ (x * y) = fourierEval χ x * fourierEval χ y := by
  let e := fourierEval χ
  have h₁ := ((hasSum_delta x).mul_right y).map e e.continuous
  have h₂ := ((hasSum_delta x).map e e.continuous).mul_right (e y)
  refine HasSum.unique h₁ ?_
  refine h₂.congr_fun fun k => ?_
  unfold e
  rw [Function.comp_apply, Function.comp_apply, smul_mul_assoc, map_smul, map_smul,
    smul_eq_mul, smul_eq_mul, fourierEval_delta_mul, fourierEval_delta, mul_assoc]

theorem norm_wiener_le (t : G) (a : ℤ → ℂ) (ha : Summable (fun j => ‖a j‖)) :
    ‖wiener t a‖ ≤ ∑' j, ‖a j‖ := by
  apply (wiener_hasSum t a ha).norm_le_of_bounded ha.hasSum
  intro j
  rw [norm_smul, (masses G).norm_delta, mul_one]

end

end OpenMultiplication.GroupL1
