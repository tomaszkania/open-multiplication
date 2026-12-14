module

public import OpenMultiplication.Prelim
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# The operator estimate in Lemma 5.1

We use a fixed tolerance instead of normalising a sequence of inverses.
For nearby invertibles u and v, openness at (b - 1, b) bounds P H Q
uniformly by a multiple of ‖P‖, where P and Q represent the inverses of
u and v and H represents a perturbation of 1. Subtract the operators at
1 and at 1 + t • s and test on the cyclic vector.
-/

namespace OpenMultiplication

open scoped Ring

section Estimate

variable {B : Type*} [NormedRing B] [NormOneClass B]

set_option maxHeartbeats 600000 in
private theorem inverse_bound {X Y U V P Q H : B} {K ε : ℝ}
    (hε : 2 * K * ε < 1 / 2)
    (hx : ‖X‖ ≤ K - 1) (hyu : ‖Y - 1 - U‖ ≤ 2 * ε) (hxv : ‖X + 1 - V‖ ≤ 2 * ε)
    (hu : U * P = 1) (hv : Q * V = 1) (hh : ‖H‖ ≤ 2)
    (hP : 1 ≤ ‖P‖) (hQ : ‖Q‖ ≤ ‖P‖) (hxy : Y * (P * H * Q) * X = 1) :
    ‖P * H * Q‖ ≤ (4 * K + 2) * ‖P‖ := by
  let D := P * H * Q
  have hud : ‖U * D‖ ≤ 2 * ‖P‖ := by
    dsimp [D]
    rw [← mul_assoc, ← mul_assoc, hu, one_mul]
    exact (norm_mul_le H Q).trans (mul_le_mul hh hQ (norm_nonneg _) (by norm_num))
  have hdv : ‖D * V‖ ≤ 2 * ‖P‖ := by
    dsimp [D]
    rw [mul_assoc, hv, mul_one]
    rw [mul_comm (2 : ℝ)]
    exact (norm_mul_le P H).trans (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  have h₁ : ‖(Y - 1) * D‖ ≤ 2 * ε * ‖D‖ + 2 * ‖P‖ := by
    apply (norm_le_norm_sub_add _ (U * D)).trans
    rw [← sub_mul]
    exact add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right hyu (norm_nonneg _))) hud
  have h₂ : ‖D * (X + 1)‖ ≤ 2 * ε * ‖D‖ + 2 * ‖P‖ := by
    apply (norm_le_norm_sub_add _ (D * V)).trans
    rw [← mul_sub, mul_comm (2 * ε)]
    exact add_le_add ((norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left hxv (norm_nonneg _))) hdv
  have h₃ : D = (Y - 1) * D * X + D * (X + 1) - 1 := by
    rw [sub_mul, one_mul, sub_mul, mul_add, mul_one, show Y * D * X = 1 from hxy]
    abel
  have h₄ : ‖D‖ ≤ (2 * ε * ‖D‖ + 2 * ‖P‖) * (K - 1) +
      (2 * ε * ‖D‖ + 2 * ‖P‖) + 1 := by
    calc
      _ = ‖(Y - 1) * D * X + D * (X + 1) - 1‖ := congrArg norm h₃
      _ ≤ _ := by
        apply (norm_sub_le _ _).trans
        rw [norm_one]
        exact add_le_add_left ((norm_add_le _ _).trans (add_le_add
          ((norm_mul_le _ _).trans (mul_le_mul h₁ hx (norm_nonneg _) ((norm_nonneg _).trans h₁))) h₂)) _
  change ‖D‖ ≤ _
  linarith only [h₄, mul_le_mul_of_nonneg_right hε.le (norm_nonneg D), hP]

end Estimate


variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]
variable {B : Type*} [NormedRing B] [NormedAlgebra ℂ B] [NormOneClass B]
open scoped Topology

omit [NormedAlgebra ℂ A] [NormOneClass A] in
private theorem factor_near (b : A) (hop : AtPair (b-1) b) {ε : ℝ} (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ u v h : A,
      ‖u - (b-1)‖ < η → ‖v-b‖ < η → ‖h-1‖ < η →
      Factors (b-1) b (v * h⁻¹ʳ * u) ε ε := by
  obtain ⟨δ, hd, hop'⟩ := hop ε he
  let f : A × A × A → A := fun p => p.2.1 * (p.2.2)⁻¹ʳ * p.1
  have hc : ContinuousAt f (b-1,b,1) :=
    (continuous_snd.fst.continuousAt.mul
      ((show ContinuousAt (Ring.inverse : A → A) ((b-1,b,(1:A)) : A × A × A).2.2 from
          NormedRing.inverse_continuousAt (1 : Aˣ)).comp (f := fun p : A × A × A => p.2.2)
        continuous_snd.snd.continuousAt)).mul continuous_fst.continuousAt
  obtain ⟨η, hη, hn⟩ := Metric.continuousAt_iff.mp hc δ hd
  refine ⟨η, hη, fun u v h hu hv hh => hop' _ ?_⟩
  have hdist : dist (u,v,h) (b-1,b,1) < η := by
    simp only [Prod.dist_eq, max_lt_iff]
    simpa only [dist_eq_norm] using
      (show ‖u-(b-1)‖ < η ∧ ‖v-b‖ < η ∧ ‖h-1‖ < η from ⟨hu,hv,hh⟩)
  have heq : f (b-1,b,1) = (b-1)*b := by simp [f, mul_sub, sub_mul]
  have h' := hn hdist
  rw [dist_eq_norm, heq] at h'
  exact h'

omit [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A] in
private theorem inverse_identity (hf : DirectlyFinite A)
    {u v h x y : A} (hu : IsUnit u) (hv : IsUnit v) (hh : IsUnit h)
    (hxy : x * y = v * h⁻¹ʳ * u) :
    y * (u⁻¹ʳ * h * v⁻¹ʳ) * x = 1 := by
  rw [mul_assoc]
  apply hf
  rw [mul_assoc, hxy, ← mul_assoc, ← mul_assoc, mul_assoc (u⁻¹ʳ * h),
    Ring.inverse_mul_cancel _ hv, mul_one, mul_assoc u⁻¹ʳ h h⁻¹ʳ, Ring.mul_inverse_cancel _ hh,
    mul_one, Ring.inverse_mul_cancel _ hu]

private theorem inverse_control (π : A →ₐ[ℂ] B) (hc : ∀ a : A, ‖π a‖ ≤ ‖a‖)
    (b : A) (hf : DirectlyFinite A) (hop : AtPair (b-1) b) :
    ∃ η L : ℝ, 0 < η ∧ 0 < L ∧ ∀ u v h : A, IsUnit u → IsUnit v →
      ‖u - (b-1)‖ < η → ‖v-b‖ < η → ‖h-1‖ < η →
      1 ≤ ‖π u⁻¹ʳ‖ → ‖π v⁻¹ʳ‖ ≤ ‖π u⁻¹ʳ‖ →
      ‖π u⁻¹ʳ * π h * π v⁻¹ʳ‖ ≤ L * ‖π u⁻¹ʳ‖ := by
  let K := ‖b - 1‖ + 2
  obtain ⟨ε, he, heK⟩ := exists_pos_mul_lt (show (0:ℝ) < 1 / 2 by norm_num) (2 * K)
  have he1 : ε ≤ 1 := by
    have hK : 2 ≤ K := by simp [K]
    nlinarith
  obtain ⟨η, hη, hop'⟩ := factor_near b hop he
  refine ⟨min η ε, 4*K+2, lt_min hη he, by unfold K; positivity, ?_⟩
  intro u v h hu hv h₁ h₂ h₃ hp hq
  obtain ⟨x, y, hx, hy, hxy⟩ := hop' u v h (lt_min_iff.mp h₁).1 (lt_min_iff.mp h₂).1
    (lt_min_iff.mp h₃).1
  have hh : ‖h - 1‖ < 1 := lt_of_lt_of_le (lt_min_iff.mp h₃).2 he1
  have hh' : IsUnit h := by
    by_contra hn
    exact nonunits.subset_compl_ball hn (mem_ball_iff_norm.mpr hh)
  have hid := congrArg π (inverse_identity hf hu hv hh' hxy)
  simp only [map_mul, map_one] at hid
  refine inverse_bound (U := π u) (V := π v) heK ?_ ?_ ?_ ?_ ?_ ?_ hp hq hid
  · apply (hc x).trans
    unfold K
    linarith [norm_le_norm_sub_add x (b - 1)]
  · rw [← map_one π, ← map_sub, ← map_sub]
    apply (hc _).trans
    rw [show y - 1 - u = (y-b) - (u - (b-1)) by abel]
    linarith [(lt_min_iff.mp h₁).2, norm_sub_le (y-b) (u - (b-1))]
  · rw [← map_one π, ← map_add, ← map_sub]
    apply (hc _).trans
    rw [show x + 1 - v = (x - (b-1)) - (v-b) by abel]
    linarith [(lt_min_iff.mp h₂).2, norm_sub_le (x - (b-1)) (v-b)]
  · rw [← map_mul, Ring.mul_inverse_cancel _ hu, map_one]
  · rw [← map_mul, Ring.inverse_mul_cancel _ hv, map_one]
  · apply (hc _).trans
    linarith [norm_le_norm_sub_add h 1, norm_one (α := A)]

omit [NormOneClass A] [CompleteSpace A] [NormOneClass B] in
private theorem inverse_large [CompleteSpace B]
    (π : A →ₐ[ℂ] B) (hc : ∀ a : A, ‖π a‖ ≤ ‖a‖)
    {a : A} (ha : ¬ IsUnit (π a)) (ha' : a ∈ closure {u : A | IsUnit u})
    {η M : ℝ} (hη : 0 < η) (hm : 0 < M) :
    ∃ u : A, IsUnit u ∧ ‖u - a‖ < η ∧ M ≤ ‖π u⁻¹ʳ‖ := by
  obtain ⟨u, hu, hdist⟩ := Metric.mem_closure_iff.mp ha' _ (lt_min hη (inv_pos.mpr hm))
  change IsUnit u at hu
  rw [dist_comm, dist_eq_norm] at hdist
  obtain ⟨hd, hd'⟩ := lt_min_iff.mp hdist
  refine ⟨u, hu, hd, ?_⟩
  by_contra! hsmall
  have he : ‖π u⁻¹ʳ * π a - 1‖ < 1 := by
    rw [show π u⁻¹ʳ * π a - 1 = π u⁻¹ʳ * π (a-u) by
      rw [map_sub, mul_sub, ← map_mul _ u⁻¹ʳ u, Ring.inverse_mul_cancel _ hu, map_one]]
    apply lt_of_le_of_lt (norm_mul_le _ _)
    have h₀ : ‖π (a-u)‖ < M⁻¹ := (hc _).trans_lt (by rwa [norm_sub_rev])
    rw [← mul_inv_cancel₀ hm.ne']
    exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hsmall.le h₀ (norm_nonneg _) hm
  have he' : IsUnit (π u⁻¹ʳ * π a) := by
    by_contra hn
    exact nonunits.subset_compl_ball hn (mem_ball_iff_norm.mpr he)
  apply ha
  have hunit := (hu.map π).mul he'
  rwa [← mul_assoc, ← map_mul, Ring.mul_inverse_cancel _ hu, map_one, one_mul] at hunit

omit [NormOneClass A] [CompleteSpace A] [NormOneClass B] in
private theorem perturbation_bound (π : A →ₐ[ℂ] B) (P Q : B)
    {t η M : ℝ} (ht : 0 < t) (hη : 2 * t < η)
    (h : ∀ w : A, ‖w-1‖ < η → ‖P * π w * Q‖ ≤ M)
    {s : A} (hs : ‖s‖ ≤ 2) :
    t * ‖P * π s * Q‖ ≤ 2 * M := by
  have he : ‖(1 : A) + (t : ℂ) • s - 1‖ < η := by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht]
    linarith [mul_le_mul_of_nonneg_left hs ht.le]
  have h₀ := h 1 (by rw [sub_self, norm_zero]; linarith)
  have h₁ := h _ he
  have hdiff := (norm_sub_le _ _).trans (add_le_add h₁ h₀)
  rw [map_add, mul_add, add_mul, add_sub_cancel_left, map_smul, mul_smul_comm,
    smul_mul_assoc, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hdiff
  rwa [two_mul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] [Nontrivial E]

omit [NormOneClass A] [CompleteSpace A] [CompleteSpace E] [Nontrivial E] in
private theorem cyclic_estimate (π : A →ₐ[ℂ] (E →L[ℂ] E)) (hc : ∀ a : A, ‖π a‖ ≤ ‖a‖)
    (v : E) (hv : ‖v‖ ≤ 1) (hlift : ∀ x : E, ‖x‖ = 1 → ∃ s : A, ‖s‖ ≤ 2 ∧ π s v = x)
    {b w : A} (hb : π b v = 0) (hw : IsUnit w)
    (P : E →L[ℂ] E) {t M : ℝ} (ht : 0 < t) (hM : 0 ≤ M)
    (h : ∀ s : A, ‖s‖ ≤ 2 → t * ‖P * π s * π w⁻¹ʳ‖ ≤ M) :
    t * ‖P‖ ≤ M * ‖w-b‖ := by
  rw [mul_comm, ← le_div_iff₀ ht]
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro x hx
  obtain ⟨s, hs, hsx⟩ := hlift x hx
  have hn : ‖π w v‖ ≤ ‖w-b‖ := by
    rw [show π w v = π (w-b) v by simp [hb]]
    exact ((π (w-b)).le_opNorm v).trans
      ((mul_le_mul (hc _) hv (norm_nonneg _) (norm_nonneg _)).trans (mul_one _).le)
  have hx' : P x = (P * π s * π w⁻¹ʳ) (π w v) := by
    rw [← mul_apply_eq_comp, mul_assoc (P * π s), ← map_mul,
      Ring.inverse_mul_cancel _ hw, map_one, mul_one, mul_apply_eq_comp, hsx]
  rw [hx', le_div_iff₀ ht, mul_comm]
  apply (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) ht.le).trans
  rw [← mul_assoc]
  exact mul_le_mul (h s hs) hn (norm_nonneg _) hM

/-- Lemma 5.1 for any contractive representation with a cyclic vector having
the indicated lift bound. The quotient module has exactly this property. -/
theorem cyclic_invertible_at_pair
    (π : A →ₐ[ℂ] (E →L[ℂ] E)) (hc : ∀ a : A, ‖π a‖ ≤ ‖a‖)
    (v : E) (hv : ‖v‖ ≤ 1) (hlift : ∀ x : E, ‖x‖ = 1 → ∃ s : A, ‖s‖ ≤ 2 ∧ π s v = x)
    (b : A) (hb : π b v = 0) (hf : DirectlyFinite A)
    (ha' : b-1 ∈ closure {u : A | IsUnit u}) (hb' : b ∈ closure {u : A | IsUnit u})
    (hop : AtPair (b-1) b) : IsUnit (π (b-1)) := by
  by_contra ha
  obtain ⟨η, L, hη, hL, h⟩ := inverse_control π hc b hf hop
  obtain ⟨t, ht, hηt⟩ := exists_pos_mul_lt hη 2
  obtain ⟨ρ, hρ, hρt⟩ := exists_pos_mul_lt ht (2 * L)
  obtain ⟨w, hw, hw'⟩ := Metric.mem_closure_iff.mp hb' _ (lt_min hη hρ)
  change IsUnit w at hw
  rw [dist_comm, dist_eq_norm] at hw'
  obtain ⟨hwη, hwρ⟩ := lt_min_iff.mp hw'
  obtain ⟨u, hu, huη, hP⟩ := inverse_large π hc ha ha' hη
    (show 0 < max 1 ‖π w⁻¹ʳ‖ by positivity)
  obtain ⟨hp, hq⟩ := max_le_iff.mp hP
  have hn := cyclic_estimate π hc v hv hlift hb hw (π u⁻¹ʳ) ht
    (show 0 ≤ 2 * (L * ‖π u⁻¹ʳ‖) by positivity)
    (fun s hs => perturbation_bound π _ _ ht hηt
      (fun z hz => h u w z hu hw huη hwη hz hp hq) hs)
  have hc' : 2 * L * ‖w-b‖ < t :=
    (mul_lt_mul_of_pos_left hwρ (by positivity : 0 < 2 * L)).trans hρt
  have hpos : 0 < ‖π u⁻¹ʳ‖ := lt_of_lt_of_le zero_lt_one hp
  linarith only [hn, mul_lt_mul_of_pos_right hc' hpos]

/-- The version of Lemma 5.1 with global openness, used for Theorem F. -/
theorem cyclic_invertible
    (π : A →ₐ[ℂ] (E →L[ℂ] E)) (hc : ∀ a : A, ‖π a‖ ≤ ‖a‖)
    (v : E) (hv : ‖v‖ ≤ 1) (hlift : ∀ x : E, ‖x‖ = 1 → ∃ s : A, ‖s‖ ≤ 2 ∧ π s v = x)
    (b : A) (hb : π b v = 0) (hop : OpenMul A) : IsUnit (π (b-1)) := by
  have hd := dense_of_zero_open (A := A) (fun x y _ => hop x y)
  exact cyclic_invertible_at_pair π hc v hv hlift b hb (directlyFinite_of_dense hd)
    (hd _) (hd _) (hop _ _)

end OpenMultiplication
