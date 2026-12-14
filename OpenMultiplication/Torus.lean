module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

/-!
# The two-torus obstruction in Theorem A

It suffices to recognise loops of winding number zero. We do so by
exhibiting continuous logarithms. The tube lemma makes the existence of
a logarithm locally constant in a continuous family of non-vanishing
loops. The non-zero monomial has no logarithm, as seen by parametrising
the circle and comparing the lifts at zero and at two pi.
-/

open Filter Topology Set
open scoped Real

namespace OpenMultiplication

section Logs

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A continuous logarithm on the given domain, without fixing a branch. -/
def HasContinuousLog (f : X → ℂ) : Prop :=
  ∃ L : X → ℂ, Continuous L ∧ ∀ x, Complex.exp (L x) = f x

theorem HasContinuousLog.mul {f g : X → ℂ}
    (hf : HasContinuousLog f) (hg : HasContinuousLog g) :
    HasContinuousLog (fun x => f x * g x) := by
  obtain ⟨L, hL, heL⟩ := hf
  obtain ⟨M, hM, heM⟩ := hg
  exact ⟨_, hL.add hM, fun x => by rw [Pi.add_apply, Complex.exp_add, heL, heM]⟩

private theorem target_ne_zero {u v : ℂ} (h : ‖u - v‖ < ‖v‖) : v ≠ 0 :=
  norm_pos_iff.mp ((norm_nonneg _).trans_lt h)

/-- The ratio takes values in the disc about 1 of radius 1, so it admits
the principal logarithm. -/
theorem hasContinuousLog_iff_of_close {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, ‖f x - g x‖ < ‖g x‖) :
    HasContinuousLog f ↔ HasContinuousLog g := by
  have hn : ∀ x, g x ≠ 0 := fun x => target_ne_zero (h x)
  have hs (x : X) : f x / g x ∈ Complex.slitPlane := by
    apply Complex.ball_one_subset_slitPlane
    rw [Metric.mem_ball, dist_eq_norm, div_sub_one (hn x), norm_div,
      div_lt_iff₀ (norm_pos_iff.mpr (hn x)), one_mul]
    exact h x
  have hL := (hf.div₀ hg hn).clog hs
  have he (x : X) := Complex.exp_log (Complex.slitPlane_ne_zero (hs x))
  constructor
  · rintro ⟨M, hM, hm⟩
    refine ⟨_, hM.sub hL, fun x => ?_⟩
    rw [Pi.sub_apply, Complex.exp_sub, hm, he, div_eq_iff (Complex.slitPlane_ne_zero (hs x))]
    exact (mul_div_cancel₀ _ (hn x)).symm
  · rintro ⟨M, hM, hm⟩
    refine ⟨_, hM.add hL, fun x => ?_⟩
    rw [Pi.add_apply, Complex.exp_add, hm, he, mul_div_cancel₀ _ (hn x)]

/-- A continuous family of nowhere-zero functions on a compact domain
admits a logarithm on one slice if and only if it does on every slice of
the same connected component. -/
theorem hasContinuousLog_slice [CompactSpace X] [PreconnectedSpace Y]
    {F : Y × X → ℂ} (hF : Continuous F) (hn : ∀ y x, F (y, x) ≠ 0)
    (y z : Y) :
    HasContinuousLog (fun x => F (y, x)) ↔ HasContinuousLog (fun x => F (z, x)) := by
  let P (t : Y) := HasContinuousLog (fun x => F (t, x))
  have hs (t : Y) : Continuous (fun x => F (t, x)) :=
    hF.comp (continuous_const.prodMk continuous_id)
  have hl : IsLocallyConstant P := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro t
    let V : Set (Y × X) := {p | ‖F p - F (t, p.2)‖ < ‖F (t, p.2)‖}
    have ht : Continuous (fun p : Y × X => F (t, p.2)) := (hs t).comp continuous_snd
    have ho : IsOpen V := isOpen_lt (hF.sub ht).norm ht.norm
    have hsub : {t} ×ˢ (univ : Set X) ⊆ V := by
      rintro ⟨u, x⟩ ⟨hu, _⟩
      change u = t at hu
      subst u
      change ‖F (t, x) - F (t, x)‖ < ‖F (t, x)‖
      rw [sub_self, norm_zero]
      exact norm_pos_iff.mpr (hn t x)
    obtain ⟨U, W, hU, _, htU, hW, hUW⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ ho hsub
    refine ⟨U, hU, htU (mem_singleton t), fun u hu => ?_⟩
    exact propext (hasContinuousLog_iff_of_close (hs u) (hs t)
      (fun x => hUW (show (u, x) ∈ U ×ˢ W from ⟨hu, hW (mem_univ x)⟩)))
  exact iff_of_eq (hl.apply_eq_of_preconnectedSpace y z)

/-- A chord passing through zero has length equal to the sum of the
moduli of its endpoints. -/
theorem chord_ne_zero {x u : ℂ} (h : ‖x - u‖ < ‖u‖ + ‖x‖)
    {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) : u + t • (x - u) ≠ 0 := by
  intro he
  have ha : t • (x - u) = -u := eq_neg_of_add_eq_zero_right he
  have hb : (1 - t) • (x - u) = x := by
    rw [sub_smul, one_smul, ha, sub_neg_eq_add, sub_add_cancel]
  have hua := congrArg norm ha
  have hxb := congrArg norm hb
  rw [norm_smul, Real.norm_of_nonneg ht, norm_neg] at hua
  rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht')] at hxb
  rw [← hua, ← hxb, ← add_mul, add_sub_cancel, one_mul] at h
  exact lt_irrefl _ h

/-- Deform a constant to the given function along straight segments avoiding
zero. Existence of a continuous logarithm is constant along this homotopy. -/
theorem hasContinuousLog_of_chord [CompactSpace X] {f : X → ℂ} {u : ℂ}
    (hf : Continuous f) (h : ∀ x, ‖f x - u‖ < ‖u‖ + ‖f x‖) : HasContinuousLog f := by
  let I := Set.Icc (0 : ℝ) 1
  let a : I := ⟨0, le_rfl, zero_le_one⟩
  let b : I := ⟨1, zero_le_one, le_rfl⟩
  let F (p : I × X) := u + (p.1 : ℝ) • (f p.2 - u)
  have hc : Continuous F :=
    continuous_const.add ((continuous_subtype_val.comp continuous_fst).smul
      ((hf.comp continuous_snd).sub continuous_const))
  have hn (t : I) (x : X) : F (t, x) ≠ 0 := chord_ne_zero (h x) t.property.1 t.property.2
  have he : HasContinuousLog (fun x => F (a, x)) := by
    refine ⟨fun _ => Complex.log u, continuous_const, fun x => ?_⟩
    have hu : u ≠ 0 := by simpa [F, a] using hn a x
    simp [F, a, Complex.exp_log hu]
  simpa [F, b] using (hasContinuousLog_slice hc hn a b).mp he

/-- The kernel of the complex exponential is discrete. -/
private theorem constant_of_exp_one [PreconnectedSpace X] {f : X → ℂ}
    (hf : Continuous f) (he : ∀ x, Complex.exp (f x) = 1) (x y : X) :
    f x = f y := by
  have hl : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro a
    have ht : Tendsto (fun b => (f b - f a).im) (𝓝 a) (𝓝 0) := by
      simpa only [Function.comp_def, Pi.sub_apply, sub_self, Complex.zero_im] using
        (Complex.continuous_im.comp (hf.sub (continuous_const (y := f a)))).tendsto a
    filter_upwards [ht.eventually_const_lt (neg_lt_zero.mpr Real.pi_pos),
      ht.eventually_lt_const Real.pi_pos] with b h₁ h₂
    have hm := Complex.log_exp h₁ h₂.le
    rw [Complex.exp_sub, he, he, div_one, Complex.log_one] at hm
    exact sub_eq_zero.mp hm.symm
  exact hl.apply_eq_of_preconnectedSpace x y

end Logs

/-- A nonconstant monomial on the circle, times a non-zero constant,
has no continuous logarithm. -/
theorem no_log_monomial {c : ℂ} (hc : c ≠ 0) {m : ℤ} (hm : m ≠ 0) :
    ¬HasContinuousLog (fun ζ : Circle => c * (ζ : ℂ) ^ m) := by
  rintro ⟨L, hL, he⟩
  let d (t : ℝ) := L (Circle.exp t) - (Complex.log c + m * ((t : ℂ) * Complex.I))
  have hd : Continuous d := by
    exact (hL.comp Circle.exp.continuous).sub
      (continuous_const.add (continuous_const.mul
        (Complex.continuous_ofReal.mul continuous_const)))
  have hde (t : ℝ) : Complex.exp (d t) = 1 := by
    unfold d
    rw [← Complex.exp_eq_exp_iff_exp_sub_eq_one, he, Complex.exp_add,
      Complex.exp_log hc, Complex.exp_int_mul]
    rfl
  have hloop : Circle.exp (2 * π) = 1 := by
    apply Circle.ext
    rw [Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.exp_two_pi_mul_I, Circle.coe_one]
  have hh := constant_of_exp_one hd hde (2 * π) 0
  unfold d at hh
  rw [hloop, Circle.exp_zero, Complex.ofReal_zero, zero_mul, mul_zero,
    Complex.ofReal_mul, Complex.ofReal_ofNat, sub_right_inj, add_right_inj] at hh
  exact mul_ne_zero (Int.cast_ne_zero.mpr hm) Complex.two_pi_I_ne_zero hh

theorem circle_exp_arg (z : Circle) : Circle.exp (Complex.arg z) = z := by
  apply Circle.ext
  rw [Circle.coe_exp]
  simpa only [Circle.norm_coe, Complex.ofReal_one, one_mul] using
    Complex.norm_mul_exp_arg_mul_I z

/-- Slicewise logarithms force the product to have winding number zero in
the second coordinate. A nearby non-zero monomial gives a contradiction.
This is the final two-torus step in Theorem A. -/
theorem torus_obstruction_chord {P R : Circle × Circle → ℂ}
    (hP : Continuous P) (hR : Continuous R)
    {z₁ z₂ : Circle} {u v c : ℂ} {m : ℤ} (hm : m ≠ 0)
    (hu : ∀ ζ : Circle, ‖P (z₁, ζ) - u‖ < ‖u‖ + ‖P (z₁, ζ)‖)
    (hv : ∀ ζ : Circle, ‖R (z₂, ζ) - v‖ < ‖v‖ + ‖R (z₂, ζ)‖)
    (hp : ∀ z ζ : Circle, ‖P (z, ζ) * R (z, ζ) - c * (ζ : ℂ) ^ m‖ < ‖c‖) : False := by
  have hs : Function.Surjective Circle.exp := fun z => ⟨Complex.arg z, circle_exp_arg z⟩
  have : ConnectedSpace Circle := hs.connectedSpace Circle.exp.continuous
  have hc : c ≠ 0 := norm_pos_iff.mp ((norm_nonneg _).trans_lt (hp 1 1))
  have hbound (z ζ : Circle) :
      ‖P (z, ζ) * R (z, ζ) - c * (ζ : ℂ) ^ m‖ < ‖c * (ζ : ℂ) ^ m‖ := by
    simpa only [norm_mul, norm_zpow, Circle.norm_coe, one_zpow, mul_one] using hp z ζ
  have hnR (z ζ : Circle) : R (z, ζ) ≠ 0 := by
    intro hz
    have hh := hbound z ζ
    rw [hz, mul_zero, zero_sub, norm_neg] at hh
    exact (lt_irrefl _ hh)
  have hcP (z : Circle) : Continuous (fun ζ => P (z, ζ)) :=
    hP.comp (continuous_const.prodMk continuous_id)
  have hcR (z : Circle) : Continuous (fun ζ => R (z, ζ)) :=
    hR.comp (continuous_const.prodMk continuous_id)
  have hlogP : HasContinuousLog (fun ζ => P (z₁, ζ)) :=
    hasContinuousLog_of_chord (hcP z₁) hu
  have hlogR : HasContinuousLog (fun ζ => R (z₂, ζ)) :=
    hasContinuousLog_of_chord (hcR z₂) hv
  have hprod := hlogP.mul ((hasContinuousLog_slice hR hnR z₂ z₁).mp hlogR)
  have hcoe : Continuous (fun ζ : Circle => (ζ : ℂ)) := continuous_subtype_val
  have hmon : Continuous (fun ζ : Circle => c * (ζ : ℂ) ^ m) :=
    continuous_const.mul (hcoe.zpow₀ m (fun ζ => Or.inl (Circle.coe_ne_zero ζ)))
  apply no_log_monomial hc hm
  exact (hasContinuousLog_iff_of_close ((hcP z₁).mul (hcR z₁)) hmon (hbound z₁)).mp hprod

/-- A strict estimate in an open disc implies the chord estimate. -/
theorem torus_obstruction {P R : Circle × Circle → ℂ}
    (hP : Continuous P) (hR : Continuous R)
    {z₁ z₂ : Circle} {u v c : ℂ} {m : ℤ} (hm : m ≠ 0)
    (hu : ∀ ζ : Circle, ‖P (z₁, ζ) - u‖ < ‖u‖)
    (hv : ∀ ζ : Circle, ‖R (z₂, ζ) - v‖ < ‖v‖)
    (hp : ∀ z ζ : Circle, ‖P (z, ζ) * R (z, ζ) - c * (ζ : ℂ) ^ m‖ < ‖c‖) : False := by
  exact torus_obstruction_chord hP hR (u := u) (v := v) (z₁ := z₁) (z₂ := z₂) hm
    (fun ζ => (hu ζ).trans_le (le_add_of_nonneg_right (norm_nonneg _)))
    (fun ζ => (hv ζ).trans_le (le_add_of_nonneg_right (norm_nonneg _))) hp

theorem circle_power_surjective {q : ℤ} (hq : q ≠ 0) :
    Function.Surjective (fun z : Circle => z ^ q) := by
  intro z
  refine ⟨Circle.exp (Complex.arg z / q), ?_⟩
  change Circle.exp (Complex.arg z / q) ^ q = z
  rw [← Circle.exp_intCast_mul, mul_div_cancel₀ _ (Int.cast_ne_zero.mpr hq)]
  exact circle_exp_arg z

/-- The quantitative form used after the push-forward to the two-torus.
The common bound on the two approximation errors must be at least
the smaller of the two uniform norms. -/
theorem torus_estimate {P R : Circle × Circle → ℂ}
    (hP : Continuous P) (hR : Continuous R)
    {u v : C(Circle, ℂ)} {c : ℂ} {q m : ℤ} (hq : q ≠ 0) (hm : m ≠ 0)
    {r : ℝ} (hu : ∀ z ζ : Circle, ‖P (z, ζ) - u (z ^ q)‖ ≤ r)
    (hv : ∀ z ζ : Circle, ‖R (z, ζ) - v (z ^ q)‖ ≤ r)
    (hp : ∀ z ζ : Circle, ‖P (z, ζ) * R (z, ζ) - c * (ζ : ℂ) ^ m‖ < ‖c‖) :
    min ‖u‖ ‖v‖ ≤ r := by
  have large (f : C(Circle, ℂ)) (hf : r < ‖f‖) : ∃ z : Circle, r < ‖f (z ^ q)‖ := by
    by_contra! h
    apply hf.not_ge
    apply f.norm_le_of_nonempty.mpr
    intro w
    obtain ⟨z, rfl⟩ := circle_power_surjective hq w
    exact h z
  by_contra! h
  obtain ⟨z₁, hz₁⟩ := large u (lt_min_iff.mp h).1
  obtain ⟨z₂, hz₂⟩ := large v (lt_min_iff.mp h).2
  exact torus_obstruction hP hR hm
    (fun ζ => (hu z₁ ζ).trans_lt hz₁) (fun ζ => (hv z₂ ζ).trans_lt hz₂) hp

end OpenMultiplication
