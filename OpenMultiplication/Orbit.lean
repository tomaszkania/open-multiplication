module

public import OpenMultiplication.Convolution
public import Mathlib.Analysis.Complex.Circle

@[expose] public section

/-!
# The functional on a cyclic double coset

A character of the two integer translation parameters descends to an orbit
when it is trivial on its stabiliser. Extending by zero off this orbit gives
a bounded weight, hence a continuous linear functional on the group algebra.
-/

namespace OpenMultiplication

open GroupL1
open scoped lp Classical

variable {G : Type*} [Group G]

private theorem bounded_weight (φ : G → ℂ) (hφ : ∀ g, ‖φ g‖ ≤ 1) :
    ∃ f : GroupL1 G →L[ℂ] ℂ, ∀ g, f ((masses G).δ g) = φ g := by
  have hb (x : ℓ¹(G, ℂ)) (g : G) : ‖x g * φ g‖ ≤ ‖x g‖ := by
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hφ g)
  have hs (x : ℓ¹(G, ℂ)) : Summable (fun g => x g * φ g) :=
    Summable.of_norm_bounded (Translation.hasSum_norm x).summable (hb x)
  let L : ℓ¹(G, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun x => ∑' g, x g * φ g
      map_add' := fun x y => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (hs x).tsum_add (hs y)
      map_smul' := fun c x => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]
        exact (hs x).tsum_mul_left c }
  let F := L.mkContinuous 1 fun x => by
    rw [one_mul]
    exact (hs x).hasSum.norm_le_of_bounded (Translation.hasSum_norm x) (hb x)
  refine ⟨F.comp (coeff G).toContinuousLinearEquiv.toContinuousLinearMap, fun g => ?_⟩
  change (∑' j, coeff G ((masses G).δ g) j * φ j) = φ g
  rw [coeff_delta, tsum_eq_single g]
  · rw [Translation.dirac, lp.single_apply_self, one_mul]
  · intro j hj
    rw [Translation.dirac, lp.single_apply_ne _ _ _ hj, zero_mul]

private theorem orbit_weight (x h : G) (z w : Circle)
    (he : ∀ m n : ℤ, x ^ m * h * x ^ n = h → z ^ m * w ^ n = 1) :
    ∃ φ : G → ℂ, (∀ g, ‖φ g‖ ≤ 1) ∧ φ h = 1 ∧
      (∀ g, φ (x * g) = (z : ℂ) * φ g) ∧
      (∀ g, φ (g * x) = (w : ℂ) * φ g) := by
  have unique (m n a b : ℤ) (e : x ^ m * h * x ^ n = x ^ a * h * x ^ b) :
      z ^ m * w ^ n = z ^ a * w ^ b := by
    have hh : x ^ (m - a) * h * x ^ (n - b) = h := by
      calc
        _ = (x ^ a)⁻¹ * (x ^ m * h * x ^ n) * (x ^ b)⁻¹ := by
          rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_sub]
          simp only [mul_assoc]
        _ = h := by rw [e, mul_assoc, mul_inv_cancel_right, inv_mul_cancel_left]
    have h' := he _ _ hh
    rw [zpow_sub, zpow_sub, ← div_eq_mul_inv, ← div_eq_mul_inv,
      div_mul_div_comm, div_eq_one] at h'
    exact h'
  let R (g : G) := ∃ a : ℤ × ℤ, x ^ a.1 * h * x ^ a.2 = g
  let φ (g : G) : ℂ := if hg : R g then ↑(z ^ hg.choose.1 * w ^ hg.choose.2) else 0
  have onOrbit (m n : ℤ) : φ (x ^ m * h * x ^ n) = ↑(z ^ m * w ^ n) := by
    have hr : R (x ^ m * h * x ^ n) := ⟨(m, n), rfl⟩
    rw [show φ (x ^ m * h * x ^ n) = _ from dite_eq_left hr, unique _ _ m n hr.choose_spec]
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · intro g
    unfold φ
    split <;> simp
  · simpa using onOrbit 0 0
  · intro g
    by_cases hg : R g
    · obtain ⟨⟨m, n⟩, rfl⟩ := hg
      rw [onOrbit, ← mul_assoc, ← mul_assoc,
        ← show x ^ (1 + m) = x * x ^ m by rw [zpow_add, zpow_one], onOrbit]
      simp only [zpow_add, zpow_one, Circle.coe_mul, mul_assoc]
    · have hnot : ¬ R (x * g) := by
        rintro ⟨⟨m, n⟩, heq⟩
        refine hg ⟨(m - 1, n), ?_⟩
        change x ^ (m - 1) * h * x ^ n = g
        rw [sub_eq_neg_add, zpow_add, zpow_neg, zpow_one,
          mul_assoc, mul_assoc, ← mul_assoc (x ^ m), heq, inv_mul_cancel_left]
      simp only [φ, dite_eq_right hg, dite_eq_right hnot, mul_zero]
  · intro g
    by_cases hg : R g
    · obtain ⟨⟨m, n⟩, rfl⟩ := hg
      rw [onOrbit, mul_assoc, ← show x ^ (n + 1) = x ^ n * x by rw [zpow_add, zpow_one],
        onOrbit]
      simp only [zpow_add, zpow_one, Circle.coe_mul]
      ac_rfl
    · have hnot : ¬ R (g * x) := by
        rintro ⟨⟨m, n⟩, heq⟩
        refine hg ⟨(m, n - 1), ?_⟩
        change x ^ m * h * x ^ (n - 1) = g
        rw [zpow_sub, zpow_one, ← mul_assoc, heq, mul_inv_cancel_right]
      simp only [φ, dite_eq_right hg, dite_eq_right hnot, mul_zero]

/-- The functional of Lemma 3.1, normalised at the point mass of `h`.
The stabiliser condition suffices without any restriction on the order of `x`. -/
theorem orbit_functional (x h : G) (z w : Circle)
    (he : ∀ m n : ℤ, x ^ m * h * x ^ n = h → z ^ m * w ^ n = 1) :
    ∃ f : GroupL1 G →L[ℂ] ℂ, f ((GroupL1.masses G).δ h) = 1 ∧
      (∀ y, f ((GroupL1.masses G).δ x * y) = (z : ℂ) * f y) ∧
      (∀ y, f (y * (GroupL1.masses G).δ x) = (w : ℂ) * f y) := by
  obtain ⟨φ, hb, hh, hl, hr⟩ := orbit_weight x h z w he
  obtain ⟨f, hf⟩ := bounded_weight φ hb
  refine ⟨f, (hf h).trans hh, ?_, ?_⟩
  · intro y
    have h₁ := ((hasSum_delta y).mul_left ((masses G).δ x)).map f f.continuous
    have h₂ := ((hasSum_delta y).map f f.continuous).mul_left (z : ℂ)
    refine HasSum.unique h₁ (h₂.congr_fun fun k => ?_)
    rw [Function.comp_apply, Function.comp_apply, mul_smul_comm, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, ← map_mul, hf, hf, hl, mul_left_comm]
  · intro y
    have h₁ := ((hasSum_delta y).mul_right ((masses G).δ x)).map f f.continuous
    have h₂ := ((hasSum_delta y).map f f.continuous).mul_left (w : ℂ)
    refine HasSum.unique h₁ (h₂.congr_fun fun k => ?_)
    rw [Function.comp_apply, Function.comp_apply, smul_mul_assoc, map_smul, map_smul,
      smul_eq_mul, smul_eq_mul, ← map_mul, hf, hf, hr, mul_left_comm]

end OpenMultiplication
