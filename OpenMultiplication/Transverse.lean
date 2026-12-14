module

public import OpenMultiplication.Fourier
public import OpenMultiplication.Endpoint
public import OpenMultiplication.Characters

@[expose] public section

/-!
# The transverse obstruction for an absolutely summable factorisation

Choose finite truncations which approximate the two Fourier transforms at
every character. The multiplier clearing the denominators on their union
makes both finite sums continuous on the same torus. Bounds on two fibres
then contradict the non-zero winding of the product.
-/

namespace OpenMultiplication

private theorem product_error {x y a b : ℂ} {M N ε : ℝ} (he : 0 < ε)
    (hx : ‖x - a‖ < ε) (hy : ‖y - b‖ < ε) (hM : ‖a‖ ≤ M) (hN : ‖y‖ ≤ N) :
    ‖x * y - a * b‖ ≤ ε * (N + M) := by
  calc
    ‖x * y - a * b‖ = ‖(x - a) * y + a * (y - b)‖ := by
      rw [sub_mul, mul_sub, sub_add_sub_cancel]
    _ ≤ ‖(x - a) * y‖ + ‖a * (y - b)‖ := norm_add_le _ _
    _ ≤ ε * N + M * ε := by
      rw [norm_mul, norm_mul]
      exact add_le_add (mul_le_mul hx.le hN (norm_nonneg _) he.le)
        (mul_le_mul hM hy.le (norm_nonneg _) ((norm_nonneg _).trans hM))
    _ = ε * (N + M) := by rw [mul_add, mul_comm M ε]

/-- The factorisation of a non-zero multiple of the point mass at w is
incompatible with the two prescribed uniform estimates on character fibres
over e, provided rational coordinates separate e and w. -/
theorem transverse_endpoint {G : Type*} [Group G] [DecidableEq G] (e w : G) (p q : G → ℚ)
    (hp : ∀ a b, p (a * b) = p a + p b) (hq : ∀ a b, q (a * b) = q a + q b)
    (pe : p e = 1) (qe : q e = 0) (pw : p w = 0) (qw : q w = 1)
    {f g : G → ℂ} (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun x => ‖g x‖))
    {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x, ∑' y, f y * g (y⁻¹ * x) = if x = w then c else 0)
    {u v : ℂ} {z₁ z₂ : Circle} {r : ℝ}
    (hu : ∀ χ : G →* Circle, χ e = z₁ → ‖fourier f χ - u‖ ≤ r)
    (hv : ∀ χ : G →* Circle, χ e = z₂ → ‖fourier g χ - v‖ ≤ r)
    (ru : r ≤ ‖u‖) (rv : r ≤ ‖v‖) : False := by
  let M := ∑' x, ‖f x‖
  let N := ∑' x, ‖g x‖
  have hM : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
  have hN : 0 ≤ N := tsum_nonneg fun _ => norm_nonneg _
  have hpos : 0 < N + M + 1 := add_pos_of_nonneg_of_pos (add_nonneg hN hM) one_pos
  obtain ⟨ε, he, hεc⟩ := exists_between (div_pos (half_pos (norm_pos_iff.mpr hc)) hpos)
  have hsmall : ε * (N + M) < ‖c‖ / 2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) he.le).trans_lt
      ((lt_div_iff₀ hpos).mp hεc)
  obtain ⟨S, hS⟩ := fourier_approx hf he
  obtain ⟨T, hT⟩ := fourier_approx hg he
  obtain ⟨m, χ, hm, hχe, hχw, hχ⟩ := torus_characters p q hp hq e w pe qe pw qw (S ∪ T)
  let P (z : Circle × Circle) := ∑ x ∈ S, f x * (χ z x : ℂ)
  let R (z : Circle × Circle) := ∑ x ∈ T, g x * (χ z x : ℂ)
  have hP : Continuous P :=
    continuous_finsetSum S fun x hx => continuous_const.mul (hχ x (Finset.mem_union_left _ hx))
  have hR : Continuous R :=
    continuous_finsetSum T fun x hx => continuous_const.mul (hχ x (Finset.mem_union_right _ hx))
  obtain ⟨a, ha⟩ := circle_power_surjective hm z₁
  obtain ⟨b, hb⟩ := circle_power_surjective hm z₂
  have triangle (x y z : ℂ) : ‖x - z‖ ≤ ‖x - y‖ + ‖y - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle x y z
  have hPM (z : Circle × Circle) : ‖P z‖ ≤ M := by
    apply (norm_sum_le S _).trans
    simp only [norm_mul, Circle.norm_coe, mul_one]
    exact hf.sum_le_tsum S (fun _ _ => norm_nonneg _)
  have hRN (z : Circle × Circle) : ‖R z‖ ≤ N := by
    apply (norm_sum_le T _).trans
    simp only [norm_mul, Circle.norm_coe, mul_one]
    exact hg.sum_le_tsum T (fun _ _ => norm_nonneg _)
  have herr (z ζ : Circle) : ‖P (z, ζ) * R (z, ζ) - c * (ζ : ℂ)^m‖ < ‖c‖ / 2 := by
    have hprod := fourier_prod hf hg w c h (χ (z, ζ))
    rw [hχw, Circle.coe_zpow] at hprod
    change fourier f (χ (z, ζ)) * fourier g (χ (z, ζ)) = c * (ζ : ℂ) ^ m at hprod
    rw [← hprod]
    exact (product_error he (hS (χ (z, ζ))) (hT (χ (z, ζ))) (fourier_bound hf _)
      (hRN (z, ζ))).trans_lt hsmall
  have lower (z ζ : Circle) : ε < ‖P (z, ζ)‖ ∧ ε < ‖R (z, ζ)‖ := by
    have hw : ‖c * (ζ : ℂ)^m‖ = ‖c‖ := by
      rw [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one]
    apply truncation_lower (w := c * (ζ : ℂ)^m) he (hPM _) (hRN _)
    · rwa [hw]
    · rw [hw]
      exact herr z ζ
  apply torus_obstruction_chord hP hR (z₁ := a) (z₂ := b) (u := u) (v := v) (c := c) hm
  · intro ζ
    have hu' := hu (χ (a, ζ)) ((hχe _).trans ha)
    apply (triangle (P (a, ζ)) (fourier f (χ (a, ζ))) u).trans_lt
    rw [add_comm]
    exact add_lt_add_of_le_of_lt (hu'.trans ru) ((hS (χ (a, ζ))).trans (lower a ζ).1)
  · intro ζ
    have hv' := hv (χ (b, ζ)) ((hχe _).trans hb)
    apply (triangle (R (b, ζ)) (fourier g (χ (b, ζ))) v).trans_lt
    rw [add_comm]
    exact add_lt_add_of_le_of_lt (hv'.trans rv) ((hT (χ (b, ζ))).trans (lower b ζ).2)
  · exact fun z ζ => (herr z ζ).trans (half_lt_self (norm_pos_iff.mpr hc))

/-- The strict-radius estimate is an immediate consequence. -/
theorem transverse {G : Type*} [Group G] [DecidableEq G] (e w : G) (p q : G → ℚ)
    (hp : ∀ a b, p (a * b) = p a + p b) (hq : ∀ a b, q (a * b) = q a + q b)
    (pe : p e = 1) (qe : q e = 0) (pw : p w = 0) (qw : q w = 1)
    {f g : G → ℂ} (hf : Summable (fun x => ‖f x‖)) (hg : Summable (fun x => ‖g x‖))
    {c : ℂ} (hc : c ≠ 0)
    (h : ∀ x, ∑' y, f y * g (y⁻¹ * x) = if x = w then c else 0)
    {u v : ℂ} {z₁ z₂ : Circle} {r : ℝ}
    (hu : ∀ χ : G →* Circle, χ e = z₁ → ‖fourier f χ - u‖ ≤ r)
    (hv : ∀ χ : G →* Circle, χ e = z₂ → ‖fourier g χ - v‖ ≤ r)
    (ru : r < ‖u‖) (rv : r < ‖v‖) : False :=
  transverse_endpoint e w p q hp hq pe qe pw qw hf hg hc h hu hv ru.le rv.le

end OpenMultiplication
