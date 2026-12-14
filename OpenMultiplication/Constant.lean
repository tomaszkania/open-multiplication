module

public import OpenMultiplication.Push
public import OpenMultiplication.Transverse

@[expose] public section

/-!
# The threshold for constant symbols

Adjoin a spare rational coordinate to the rational image of the group.
For constant symbols every character lies in the required norm balls, so
the first coordinate may serve as the transverse direction. The second
coordinate, divided by the non-zero exponent, sends the prescribed point
mass to 1. No passage to an ultrapower is needed.
-/

namespace OpenMultiplication.GroupL1

open scoped Classical
variable {G : Type*} [Group G]

set_option synthInstance.maxHeartbeats 150000 in
private theorem near_one (x : GroupL1 G) (χ : G →* Circle) :
    ‖fourier (coeff G x) χ - 1‖ ≤ ‖x - 1‖ := by
  have he : fourierEval χ 1 = 1 := by
    simpa only [map_one (masses G).δ, map_one χ, Circle.coe_one] using fourierEval_delta χ 1
  change ‖fourierEval χ x - 1‖ ≤ _
  rw [← he, ← map_sub (fourierEval χ)]
  exact norm_fourierEval_le χ _

private theorem product_coeff {x y : GroupL1 G} {w : G} {c : ℂ}
    (h : x * y = c • (masses G).δ w) (g : G) :
    ∑' z, coeff G x z * coeff G y (z⁻¹ * g) = if g = w then c else 0 := by
  rw [← coeff_mul, h]
  change c * coeff G ((masses G).δ w) g = _
  rw [coeff_delta, Translation.dirac]
  by_cases hg : g = w
  · rw [hg, lp.single_apply_self, mul_one, ite_eq_left rfl]
  · rw [lp.single_apply_ne _ _ _ hg, mul_zero, ite_eq_right hg]

/-- For the two constant symbols 1 in Theorem A the threshold K may be
taken to be 1, for every non-zero scalar. -/
theorem constant_symbol_bound (t : G) (ht : ¬ IsOfFinOrder (Group.Abelianization.of t))
    (k : ℤ) (hk : k ≠ 0) {c : ℂ} (hc : c ≠ 0) (A B : GroupL1 G)
    (h : A * B = c • (masses G).δ (t^k)) : 1 ≤ max ‖A-1‖ ‖B-1‖ := by
  by_contra! hsmall
  let H := Multiplicative ℚ × Multiplicative ℚ
  obtain ⟨ρ, hρ⟩ := to_rationals t ht
  let σ : G →* H := (1 : G →* Multiplicative ℚ).prod ρ
  let e : H := (Multiplicative.ofAdd 1, 1)
  let w : H := σ (t^k)
  let p (x : H) := x.1.toAdd
  let q (x : H) := x.2.toAdd / (k : ℚ)
  have hp (x y : H) : p (x*y) = p x + p y := rfl
  have hq (x y : H) : q (x*y) = q x + q y := add_div _ _ _
  have qe : q e = 0 := zero_div _
  have qw : q w = 1 := by
    change (ρ (t^k)).toAdd / (k : ℚ) = 1
    rw [map_zpow, hρ, toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul,
      mul_one, div_self (Int.cast_ne_zero.mpr hk)]
  have he : push σ A * push σ B = c • (masses H).δ w := by
    rw [← push_mul, h, map_smul, push_delta]
  have bound (X : GroupL1 G) (χ : H →* Circle) :
      ‖fourier (coeff H (push σ X)) χ - 1‖ ≤ ‖X-1‖ := by
    apply (near_one _ _).trans
    rw [← push_one σ]
    exact norm_push_sub_le σ _ _
  have hr : max ‖A-1‖ ‖B-1‖ < ‖(1 : ℂ)‖ := by rwa [norm_one]
  let _ : DecidableEq H := fun x y => Classical.propDecidable (x = y)
  exact transverse e w p q hp hq rfl qe rfl qw
    (Translation.hasSum_norm (coeff H (push σ A))).summable
    (Translation.hasSum_norm (coeff H (push σ B))).summable hc (product_coeff he)
    (z₁ := 1) (z₂ := 1) (u := 1) (v := 1)
    (fun χ _ => (bound A χ).trans (le_max_left _ _))
    (fun χ _ => (bound B χ).trans (le_max_right _ _)) hr hr

end OpenMultiplication.GroupL1
