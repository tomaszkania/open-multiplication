module

public import OpenMultiplication.Defs
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The scalar-product hypothesis in Theorem C

The proof works with powers instead of quotients. If `x * y = 0` in a reversible
algebra, then `(a - x)^n * y = a^n * y`. A carefully rescaled pair therefore
gives a norm inequality for every power. These inequalities pass to the closure
of the units before we take the limit in Gelfand's formula.
-/

open Filter Topology

namespace OpenMultiplication

/-- A common radius at scale `1/2` for all pairs whose product is a scalar. -/
def ScalarOpen (A : Type*) [NormedRing A] [NormedAlgebra ℂ A] (ρ : ℝ) : Prop :=
  ∀ a b : A, (∃ z : ℂ, a * b = z • (1 : A)) →
    ∀ c : A, ‖c - a * b‖ < ρ → Factors a b c (1 / 2) (1 / 2)

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] {ρ : ℝ}

theorem ScalarOpen.zero_open (h : ScalarOpen A ρ) (hr : 0 < ρ) :
    ∀ a b : A, a * b = 0 → AtPair a b := by
  intro a b hab ε hε
  let k : ℂ := ↑(2 * ε)
  have hk : k ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have kn : ‖k‖ = 2 * ε := Complex.norm_of_nonneg (by positivity)
  have kk : 0 < ‖k * k‖ := norm_pos_iff.mpr (mul_ne_zero hk hk)
  refine ⟨‖k * k‖ * ρ, mul_pos kk hr, ?_⟩
  intro c hc
  rw [hab, sub_zero] at hc
  have hp : (k⁻¹ • a) * (k⁻¹ • b) = 0 := by
    rw [smul_mul_smul_comm, hab, smul_zero]
  have hc' : ‖(k * k)⁻¹ • c - (k⁻¹ • a) * (k⁻¹ • b)‖ < ρ := by
    rw [hp, sub_zero, norm_smul, norm_inv, inv_mul_lt_iff₀ kk]
    exact hc
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    h _ _ ⟨0, hp.trans (zero_smul ℂ (1 : A)).symm⟩ _ hc'
  have bound (z w : A) (hz : ‖z - k⁻¹ • w‖ < 1 / 2) : ‖k • z - w‖ < ε := by
    have hh := mul_lt_mul_of_pos_left hz (norm_pos_iff.mpr hk)
    rw [← norm_smul, smul_sub, smul_inv_smul₀ hk, kn] at hh
    linarith
  refine ⟨k • x, k • y, bound x a hx, bound y b hy, ?_⟩
  rw [smul_mul_smul_comm, hxy, smul_inv_smul₀ (mul_ne_zero hk hk)]

omit [NormedAlgebra ℂ A] in
private theorem pow_sub_mul_of_zero (rev : Reversible A) {x y : A}
    (hxy : x * y = 0) (a : A) (n : ℕ) : (a - x)^n * y = a^n * y := by
  induction n with
  | zero => simp
  | succ n ih =>
    have he : x * (a ^ n * y) = 0 := rev _ _ (by rw [mul_assoc, rev _ _ hxy, mul_zero])
    rw [pow_succ', pow_succ' a, mul_assoc, ih, sub_mul, he, sub_zero, mul_assoc]

variable [NormOneClass A]

private theorem power_estimate_unit (h : ScalarOpen A ρ) (rev : Reversible A)
    (u : Aˣ) (t : ℝ) (ht : 0 < t) (htr : t < ρ) (n : ℕ) :
    (4 * t * ‖(u : A)‖)^n ≤ ‖(u : A)^n‖ := by
  have : Nontrivial A := ⟨0, 1, fun h01 => by simpa using congrArg norm h01⟩
  have hu : 0 < ‖(u : A)‖ := norm_pos_iff.mpr u.ne_zero
  let m := 2 * ‖(u : A)‖
  have hm : 0 < m := mul_pos (by norm_num) hu
  let a := (↑(t * m) : ℂ) • (↑u⁻¹ : A)
  let b := (↑m : ℂ)⁻¹ • (u : A)
  have hsc : (↑(t * m) : ℂ) * (↑m : ℂ)⁻¹ = ↑t := by
    rw [Complex.ofReal_mul, mul_inv_cancel_right₀ (Complex.ofReal_ne_zero.mpr hm.ne')]
  have hab : a * b = (↑t : ℂ) • (1 : A) := by
    unfold a b
    rw [smul_mul_smul_comm, hsc, u.inv_mul]
  have hb : ‖b‖ = 1 / 2 := by
    unfold b
    rw [norm_smul, norm_inv, Complex.norm_of_nonneg hm.le]
    unfold m
    field_simp
  have hab' : ‖(0 : A) - a * b‖ < ρ := by
    rw [zero_sub, norm_neg, hab, norm_smul, Complex.norm_of_nonneg ht.le, norm_one, mul_one]
    exact htr
  obtain ⟨x, y, hx, hy, hxy⟩ := h a b ⟨↑t, hab⟩ 0 hab'
  have hy' : 0 < ‖y‖ := by
    apply norm_pos_iff.mpr
    intro he
    rw [he, zero_sub, norm_neg, hb] at hy
    exact (lt_irrefl _ hy)
  have hpow : (u : A)^n * ((a - x)^n * y) = (↑(t * m) : ℂ)^n • y := by
    rw [pow_sub_mul_of_zero rev hxy, ← mul_assoc]
    unfold a
    rw [smul_pow, mul_smul_comm, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
      inv_pow, Units.mul_inv, smul_mul_assoc, one_mul]
  have hnorm : (t * m)^n * ‖y‖ ≤ ‖(u : A)^n‖ * ((1/2)^n * ‖y‖) := by
    calc
      _ = ‖(↑(t * m) : ℂ)^n • y‖ := by
        rw [norm_smul, norm_pow, Complex.norm_of_nonneg (mul_pos ht hm).le]
      _ = ‖(u : A)^n * ((a - x)^n * y)‖ := by rw [hpow]
      _ ≤ ‖(u : A)^n‖ * ‖(a - x)^n * y‖ := norm_mul_le _ _
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
        apply (norm_mul_le _ _).trans
        apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
        apply (norm_pow_le _ _).trans
        rw [norm_sub_rev]
        exact pow_le_pow_left₀ (norm_nonneg _) hx.le n
  rw [← mul_assoc ‖(u : A)^n‖, mul_le_mul_iff_left₀ hy'] at hnorm
  apply (mul_le_mul_iff_left₀ (show 0 < ((1/2 : ℝ)^n) by positivity)).mp
  rw [← mul_pow, show 4 * t * ‖(u : A)‖ * (1/2) = t * m by unfold m; ring]
  exact hnorm

/-- The power bound for any element, obtained from that for units by continuity. -/
theorem ScalarOpen.power_bound (h : ScalarOpen A ρ)
    (hd : Dense {a : A | IsUnit a}) (rev : Reversible A)
    (t : ℝ) (ht : 0 < t) (htr : t < ρ) (a : A) (n : ℕ) :
    (4 * t * ‖a‖)^n ≤ ‖a^n‖ := by
  let S := {z : A | (4 * t * ‖z‖)^n ≤ ‖z^n‖}
  have closed : IsClosed S := isClosed_le
    ((continuous_const.mul continuous_id.norm).pow n) ((continuous_id.pow n).norm)
  have incl : {z : A | IsUnit z} ⊆ S := by
    rintro z ⟨u, rfl⟩
    exact power_estimate_unit h rev u t ht htr n
  exact closure_minimal incl closed (hd a)

/-- The quantitative estimate of Theorem C, prior to deducing commutativity. -/
theorem spectral_bound [CompleteSpace A] (ρ : ℝ) (hr : 0 < ρ) (h : ScalarOpen A ρ)
    (hd : Dense {a : A | IsUnit a}) (rev : Reversible A) (a : A) :
    ‖a‖ ≤ (1 / (4 * ρ)) * (spectralRadius ℂ a).toReal := by
  rw [spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal (gelfandRadius_nonneg a),
    one_div, le_inv_mul_iff₀ (by positivity : 0 < 4 * ρ)]
  have lim : Tendsto (fun t : ℝ => 4 * t * ‖a‖) (𝓝[<] ρ) (𝓝 (4 * ρ * ‖a‖)) :=
    ((continuous_const.mul continuous_id).mul continuous_const).continuousWithinAt
  apply le_of_tendsto lim
  filter_upwards [eventually_mem_nhdsWithin,
    (lt_mem_nhds hr : Set.Ioi (0 : ℝ) ∈ 𝓝 ρ) |> mem_nhdsWithin_of_mem_nhds] with t htr ht
  change t < ρ at htr
  change 0 < t at ht
  apply ge_of_tendsto (tendsto_gelfandRadius a)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have hp : 0 ≤ 4 * t * ‖a‖ := by positivity
  have aux := Real.rpow_le_rpow (pow_nonneg hp n) (h.power_bound hd rev t ht htr a n)
    (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  rwa [Real.pow_rpow_inv_natCast hp hn.ne'] at aux

end OpenMultiplication
