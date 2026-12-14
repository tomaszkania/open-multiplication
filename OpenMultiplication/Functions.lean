module

public import OpenMultiplication.Phase
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Uniform openness for complex continuous functions

Fix a scale t. Outside the set where both original factors have modulus
smaller than t, correct the second factor by a regularised division and
recover the first by exact division wherever necessary. Extend the
difference of the new moduli by Tietze. The product and this difference
determine two nonnegative moduli. Finally extend the phases.
-/

namespace OpenMultiplication
namespace FunctionProof

open scoped ComplexConjugate

universe u

noncomputable section

/-- A continuous regularisation of division by the first factor. -/
private def correction (t : ℝ) (a b c : ℂ) : ℂ :=
  b + conj a * (c - a * b) / ((max (t ^ 2) (‖a‖ ^ 2) : ℝ) : ℂ)

private theorem correction_mul {t : ℝ} (ht : 0 < t) (a b c : ℂ) (ha : t ≤ ‖a‖) :
    a * correction t a b c = c := by
  have hn : (↑(‖a‖ ^ 2) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (ht.trans_le ha).ne')
  unfold correction
  rw [max_eq_right (pow_le_pow_left₀ ht.le ha 2), mul_add, ← mul_div_assoc,
      ← mul_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      mul_div_cancel_left₀ _ hn, add_sub_cancel]

private theorem correction_error {t : ℝ} (ht : 0 < t) (a b c : ℂ)
    (hc : ‖c - a * b‖ < t ^ 2 / 4) :
    ‖correction t a b c - b‖ < t / 4 := by
  let m := max (t ^ 2) (‖a‖ ^ 2)
  have hm : 0 < m := lt_of_lt_of_le (sq_pos_of_pos ht) (le_max_left _ _)
  have hp : ‖a‖ * t ≤ m := by
    rcases le_total ‖a‖ t with h | h
    · exact le_trans (by nlinarith : ‖a‖ * t ≤ t ^ 2) (le_max_left _ _)
    · exact le_trans (by nlinarith [norm_nonneg a] : ‖a‖ * t ≤ ‖a‖ ^ 2) (le_max_right _ _)
  unfold correction
  rw [add_sub_cancel_left]
  rw [norm_div, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos hm, div_lt_iff₀ hm]
  by_cases ha : ‖a‖ = 0
  · rw [ha, zero_mul]
    exact mul_pos (by linarith) hm
  · nlinarith [mul_lt_mul_of_pos_left hc ((norm_nonneg a).lt_of_ne (Ne.symm ha)),
      mul_le_mul_of_nonneg_right hp ht.le]

private theorem correction_ne {t : ℝ} (ht : 0 < t) (a b c : ℂ)
    (hc : ‖c - a * b‖ < t ^ 2 / 4) (hb : t ≤ ‖b‖) :
    correction t a b c ≠ 0 := by
  intro hz
  have h := correction_error ht a b c hc
  rw [hz, zero_sub, norm_neg] at h
  linarith

private theorem first_error {t : ℝ} (ht : 0 < t) (a b c v : ℂ)
    (ha : ‖a‖ ≤ t) (hb : t ≤ ‖b‖)
    (hc : ‖c - a * b‖ < t ^ 2 / 4) (hv : ‖v - b‖ < t / 4) :
    ‖c / v - a‖ < t := by
  have hv' : 3 * t / 4 < ‖v‖ := by
    have := norm_sub_norm_le b v
    rw [norm_sub_rev] at this
    linarith
  have hv₀ : 0 < ‖v‖ := by linarith
  rw [div_sub' (norm_pos_iff.mp hv₀), mul_comm v a, norm_div, div_lt_iff₀ hv₀]
  have hid : c - a * v = (c - a * b) - a * (v - b) := by ring
  rw [hid]
  apply lt_of_le_of_lt (norm_sub_le _ _)
  rw [norm_mul]
  nlinarith [mul_le_mul ha hv.le (norm_nonneg _) ht.le, mul_lt_mul_of_pos_left hv' ht]

variable {X : Type u} [TopologicalSpace X]

/-- On the closed set where at least one original factor is large, find
continuous factors close to the given ones. -/
private theorem outer_factors (f g h : C(X, ℂ)) {t : ℝ} (ht : 0 < t)
    (hd : ∀ x, ‖h x - f x * g x‖ < t ^ 2 / 4) :
    ∃ (K : Set X) (F G : X → ℂ), IsClosed K ∧ ContinuousOn F K ∧ ContinuousOn G K ∧
      (∀ x ∈ K, ‖F x - f x‖ < t ∧ ‖G x - g x‖ < t ∧ F x * G x = h x) ∧
      ∀ x ∉ K, ‖f x‖ < t ∧ ‖g x‖ < t := by
  let L : Set X := {x | t ≤ ‖f x‖}
  let R : Set X := {x | ‖f x‖ ≤ t} ∩ {x | t ≤ ‖g x‖}
  have hL : IsClosed L := isClosed_le continuous_const f.continuous.norm
  have hR : IsClosed R := (isClosed_le f.continuous.norm continuous_const).inter
    (isClosed_le continuous_const g.continuous.norm)
  let G (x : X) := correction t (f x) (g x) (h x)
  let F (x : X) := if t ≤ ‖f x‖ then f x else h x / G x
  have hG : Continuous G := by
    have hn (x : X) : (↑(max (t ^ 2) (‖f x‖ ^ 2)) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt (lt_of_lt_of_le (sq_pos_of_pos ht) (le_max_left _ _)))
    unfold G correction
    exact g.continuous.add
      ((f.continuous.star.mul (h.continuous.sub (f.continuous.mul g.continuous))).div
        (Complex.continuous_ofReal.comp (continuous_const.max (f.continuous.norm.pow 2))) hn)
  have hnR : ∀ x ∈ R, G x ≠ 0 :=
    fun x hx => correction_ne ht (f x) (g x) (h x) (hd x) hx.2
  have hFL : L.EqOn F f := fun x hx => ite_eq_left hx
  have hFR : R.EqOn F (⇑h / G) := by
    intro x hx
    change (if t ≤ ‖f x‖ then f x else h x / G x) = h x / G x
    split
    · exact (eq_div_iff (hnR x hx)).mpr (correction_mul ht _ _ _ ‹_›)
    · rfl
  have hF : ContinuousOn F (L ∪ R) :=
    (f.continuous.continuousOn.congr hFL).union_of_isClosed
      ((h.continuous.continuousOn.div hG.continuousOn hnR).congr hFR) hL hR
  refine ⟨L ∪ R, F, G, hL.union hR, hF, hG.continuousOn, ?_, ?_⟩
  · intro x hx
    have herr : ‖G x - g x‖ < t / 4 := correction_error ht _ _ _ (hd x)
    rcases hx with hx | hx
    · rw [hFL hx]
      exact ⟨by simpa using ht, by linarith, correction_mul ht _ _ _ hx⟩
    · rw [hFR hx, Pi.div_apply]
      exact ⟨first_error ht _ _ _ _ hx.1 hx.2 (hd x) herr, by linarith,
        div_mul_cancel₀ _ (hnR x hx)⟩
  · intro x hx
    have hf : ‖f x‖ < t := lt_of_not_ge (fun h => hx (.inl h))
    exact ⟨hf, lt_of_not_ge (fun h => hx (.inr ⟨hf.le, h⟩))⟩

variable [CompactSpace X] [T2Space X]

/-- Extend the difference of moduli, staying within 2t of the original
difference. -/
private theorem extend_difference (f g : C(X, ℂ)) {t : ℝ} (ht : 0 < t)
    {K : Set X} (hK : IsClosed K) {F G : X → ℂ}
    (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hclose : ∀ x ∈ K, ‖F x - f x‖ < t ∧ ‖G x - g x‖ < t) :
    ∃ d : X → ℝ, Continuous d ∧ (∀ x ∈ K, d x = ‖F x‖ - ‖G x‖) ∧
      ∀ x, |d x - (‖f x‖ - ‖g x‖)| ≤ 2 * t := by
  let d₀ : C(K, ℝ) :=
    ⟨fun x => ‖F x‖ - ‖G x‖ - (‖f x‖ - ‖g x‖),
      (hF.domRestrict.norm.sub hG.domRestrict.norm).sub
        ((f.continuous.norm.sub g.continuous.norm).comp continuous_subtype_val)⟩
  have hd₀ (x : K) : d₀ x ∈ Set.Icc (-(2 * t)) (2 * t) := by
    obtain ⟨h₁, h₂⟩ := hclose x x.property
    have hu := abs_lt.mp ((abs_norm_sub_norm_le (F x) (f x)).trans_lt h₁)
    have hv := abs_lt.mp ((abs_norm_sub_norm_le (G x) (g x)).trans_lt h₂)
    change -(2*t) ≤ ‖F x‖ - ‖G x‖ - (‖f x‖ - ‖g x‖) ∧
      ‖F x‖ - ‖G x‖ - (‖f x‖ - ‖g x‖) ≤ 2*t
    constructor <;> linarith
  obtain ⟨D, hD, hDK⟩ := d₀.exists_restrict_eq_forall_mem_of_closed hd₀
    ⟨0, by constructor <;> linarith⟩ hK
  refine ⟨fun x => D x + (‖f x‖ - ‖g x‖),
    D.continuous.add (f.continuous.norm.sub g.continuous.norm), ?_, ?_⟩
  · intro x hx
    have hDx : D x = ‖F x‖ - ‖G x‖ - (‖f x‖ - ‖g x‖) :=
      DFunLike.congr_fun hDK (⟨x, hx⟩ : K)
    exact (congrArg (· + (‖f x‖ - ‖g x‖)) hDx).trans (sub_add_cancel _ _)
  · intro x
    rw [add_sub_cancel_right]
    exact abs_le.mpr (hD x)

/-- If r and s are nonnegative then their product and difference determine
them uniquely. -/
private theorem recover_sum {d a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : d = a - b) (hc : c = a*b) :
    Real.sqrt (d^2 + 4*c) = a + b := by
  rw [hd, hc, show (a - b)^2 + 4*(a*b) = (a+b)^2 by ring, Real.sqrt_sq (by positivity)]

private theorem inner_size {t d : ℝ} (ht : 0 < t) (a b c : ℂ)
    (ha : ‖a‖ < t) (hb : ‖b‖ < t) (hc : ‖c - a*b‖ < t^2/4)
    (hd : |d - (‖a‖ - ‖b‖)| ≤ 2*t) :
    (Real.sqrt (d^2 + 4*‖c‖) + d) / 2 ≤ 4*t ∧
    (Real.sqrt (d^2 + 4*‖c‖) - d) / 2 ≤ 4*t := by
  have hd' := abs_le.mp hd
  have hdL : -(3*t) ≤ d := by linarith [norm_nonneg a]
  have hdU : d ≤ 3*t := by linarith [norm_nonneg b]
  have hc' : ‖c‖ < 2*t^2 := by
    have hu := norm_sub_norm_le c (a*b)
    rw [norm_mul] at hu
    nlinarith [mul_le_mul ha.le hb.le (norm_nonneg _) ht.le, sq_pos_of_pos ht]
  have hz : Real.sqrt (d^2 + 4*‖c‖) ≤ 5*t := by
    apply Real.sqrt_le_iff.mpr
    have hsq := mul_nonneg (sub_nonneg.mpr hdU) (show 0 ≤ d + 3*t by linarith)
    exact ⟨by linarith, by nlinarith⟩
  constructor <;> linarith

/-- A direct estimate for the open multiplication modulus, with no external
hypothesis beyond the circle-extension property. -/
theorem continuous_factors (hX : DimLEOne X) (f g h : C(X, ℂ)) {t : ℝ}
    (ht : 0 < t) (hd : ‖h - f*g‖ < t^2/4) : Factors f g h (5*t) (5*t) := by
  have hd' (x : X) : ‖h x - f x * g x‖ < t^2/4 :=
    ((h-f*g).norm_coe_le_norm x).trans_lt hd
  obtain ⟨K, F, G, hK, hF, hG, hK', hsmall⟩ := outer_factors f g h ht hd'
  obtain ⟨d, hdc, hdK, hdB⟩ := extend_difference f g ht hK hF hG
    (fun x hx => ⟨(hK' x hx).1, (hK' x hx).2.1⟩)
  let w (x : X) := Real.sqrt (d x ^ 2 + 4*‖h x‖)
  let r (x : X) := (w x + d x) / 2
  let s (x : X) := (w x - d x) / 2
  have hw : Continuous w := by unfold w; fun_prop
  have hr : Continuous r := by unfold r; fun_prop
  have hs : Continuous s := by unfold s; fun_prop
  have hr0 (x : X) : 0 ≤ r x := by
    have hwd : -d x ≤ w x := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (h x)])
    unfold r
    linarith
  have hs0 (x : X) : 0 ≤ s x := by
    have hwd : d x ≤ w x := Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (h x)])
    unfold s
    linarith
  have hprod (x : X) : r x * s x = ‖h x‖ := by
    have hw2 : w x ^ 2 = d x ^ 2 + 4*‖h x‖ := Real.sq_sqrt (by positivity)
    unfold r s
    nlinarith
  have hprodK (x : X) (hx : x ∈ K) : F x * G x = h x := (hK' x hx).2.2
  have hwK (x : X) (hx : x ∈ K) : w x = ‖F x‖ + ‖G x‖ :=
    recover_sum (norm_nonneg _) (norm_nonneg _) (hdK x hx)
      (by rw [← hprodK x hx, norm_mul])
  have hrK (x : X) (hx : x ∈ K) : ‖F x‖ = r x := by
    unfold r
    linarith [hwK x hx, hdK x hx]
  have hsK (x : X) (hx : x ∈ K) : ‖G x‖ = s x := by
    unfold s
    linarith [hwK x hx, hdK x hx]
  obtain ⟨U, V, hU, hV, hUr, hVs, hUV, hUK, hVK⟩ := extend_pair hX h r s
    h.continuous hr hs hr0 hs0 hprod K hK F G hF hG hrK hsK hprodK
  have hin (x : X) (hx : x ∉ K) : r x ≤ 4*t ∧ s x ≤ 4*t :=
    inner_size ht _ _ _ (hsmall x hx).1 (hsmall x hx).2 (hd' x) (hdB x)
  refine ⟨⟨U, hU⟩, ⟨V, hV⟩, ?_, ?_, ContinuousMap.ext hUV⟩
  · apply (ContinuousMap.norm_lt_iff _ (by positivity)).mpr
    intro x
    change ‖U x - f x‖ < 5*t
    by_cases hx : x ∈ K
    · rw [hUK hx]
      linarith [(hK' x hx).1]
    · linarith [norm_sub_le (U x) (f x), hUr x, (hin x hx).1, (hsmall x hx).1]
  · apply (ContinuousMap.norm_lt_iff _ (by positivity)).mpr
    intro x
    change ‖V x - g x‖ < 5*t
    by_cases hx : x ∈ K
    · rw [hVK hx]
      linarith [(hK' x hx).2.1]
    · linarith [norm_sub_le (V x) (g x), hVs x, (hin x hx).2, (hsmall x hx).2]

end

end FunctionProof

universe u

/-- On a compact Hausdorff space with the circle-extension property a radius
of ε²/100 suffices for balls of radius ε. -/
theorem continuousMap_radius {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (hX : DimLEOne X) {ε : ℝ} (hε : 0 < ε) (f g h : C(X, ℂ))
    (hd : ‖h - f*g‖ < ε^2 / 100) : Factors f g h ε ε := by
  have ht : 0 < ε / 5 := by positivity
  have hd' : ‖h - f*g‖ < (ε / 5)^2 / 4 := by
    rwa [show (ε / 5)^2 / 4 = ε^2 / 100 by ring]
  have hres := FunctionProof.continuous_factors hX f g h ht hd'
  rwa [show 5 * (ε / 5) = ε by ring] at hres

/-- The sufficient half of the result cited from Kania–Maślany. -/
theorem DimLEOne.uniformMul {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] (hX : DimLEOne X) : UniformMul C(X, ℂ) :=
  fun ε hε => ⟨ε^2 / 100, by positivity, continuousMap_radius hX hε⟩

theorem HasDimOneModel.uniformMul {A : Type u} [CStarAlgebra A]
    (h : HasDimOneModel A) : UniformMul A := by
  obtain ⟨X, _, _, _, hdim, ⟨e⟩⟩ := h
  exact hdim.uniformMul.mapStarEquiv e.symm

/-- Theorem E(ii), using the circle-extension characterisation of dimension. -/
theorem theoremEii {A : Type u} [CStarAlgebra A] :
    (OpenMul A ↔ UniformMul A) ∧ (OpenMul A ↔ HasDimOneModel A) :=
  ⟨⟨fun h => h.hasDimOneModel.uniformMul, fun h => h.openMul⟩,
    ⟨fun h => h.hasDimOneModel, fun h => h.uniformMul.openMul⟩⟩

end OpenMultiplication
