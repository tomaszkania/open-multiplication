module

public import OpenMultiplication.Residual
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.Algebra.Algebra.Equiv

@[expose] public section

/-!
# Zero product determination for C(K)

Subtract the bilinear map (f, g) ↦ T(1, fg), so that the resulting map
vanishes on pairs (1, g). Fix g. To prove vanishing on real arguments f
it suffices to obtain a bound independent of nonnegative f, since we can
apply the bound to n(f + ‖f‖).

Triangular functions Hᵢ of f form a finite partition of unity. Replace f
in each term T(f, Hᵢg) by a bounded function Lᵢ agreeing with f − i
where Hᵢ is nonzero. Within each residue class modulo four, all mixed
products LᵢHⱼ with i ≠ j vanish. The contribution from that class is a
single evaluation on sums of functions with pairwise disjoint supports.
-/

namespace OpenMultiplication
namespace CK
open Finset
noncomputable section
universe u

variable {K : Type u} [TopologicalSpace K] [CompactSpace K]
variable {X : Type u} [NormedAddCommGroup X] [NormedSpace ℂ X]

private def ramp (x : ℝ) := min 1 (max 0 x)
private def hat (x : ℝ) := ramp (x + 1) - ramp x
private def localise (x : ℝ) := x * ramp (2 - |x|)

private lemma hat_support {x : ℝ} (h : hat x ≠ 0) : |x| < 1 := by
  apply abs_lt.mpr
  constructor
  · by_contra! h'
    exact h (by simp [hat, ramp, max_eq_left (show x + 1 ≤ 0 by linarith),
      max_eq_left (show x ≤ 0 by linarith)])
  · by_contra! h'
    exact h (by simp [hat, ramp, min_eq_left (show 1 ≤ max 0 x from h'.trans (le_max_right ..)),
      min_eq_left (show 1 ≤ max 0 (x + 1) from le_max_of_le_right (by linarith))])

private lemma hat_bound (x : ℝ) : |hat x| ≤ 1 := by
  have H (t : ℝ) : 0 ≤ ramp t ∧ ramp t ≤ 1 :=
    ⟨le_min zero_le_one (le_max_left ..), min_le_left ..⟩
  unfold hat
  exact abs_le.mpr ⟨by linarith [H x, H (x + 1)], by linarith [H x, H (x + 1)]⟩

private lemma loc_support {x : ℝ} (h : localise x ≠ 0) : |x| < 2 := by
  by_contra! h'
  exact h (by simp [localise, ramp, max_eq_left (show 2 - |x| ≤ 0 by linarith)])

private lemma loc_bound (x : ℝ) : |localise x| ≤ 2 := by
  by_cases h : localise x = 0
  · simp [h]
  have h' := loc_support h
  rw [localise, abs_mul, abs_of_nonneg (show 0 ≤ ramp _ from
    le_min zero_le_one (le_max_left ..))]
  exact (mul_le_of_le_one_right (abs_nonneg x) (min_le_left ..)).trans h'.le

private def residue (i : ℕ) : Fin 4 := ⟨i % 4, by omega⟩

private lemma unique_index {x : ℝ} {i j : ℕ} (hc : residue i = residue j)
    (hi : |x - i| < 2) (hj : |x - j| < 2) : i = j := by
  have h : i % 4 = j % 4 := congrArg Fin.val hc
  have hij : (i : ℝ) < j + 4 := by linarith [abs_lt.mp hi, abs_lt.mp hj]
  have hji : (j : ℝ) < i + 4 := by linarith [abs_lt.mp hi, abs_lt.mp hj]
  have : i < j + 4 := by exact_mod_cast hij
  have : j < i + 4 := by exact_mod_cast hji
  omega

private lemma block_bound (S : Finset ℕ) (f : ℕ → C(K, ℂ)) (r : ℝ) (hr : 0 ≤ r)
    (hb : ∀ i x, ‖f i x‖ ≤ r)
    (hu : ∀ i ∈ S, ∀ j ∈ S, ∀ x, f i x ≠ 0 → f j x ≠ 0 → i = j) :
    ‖∑ i ∈ S, f i‖ ≤ r := by
  apply (ContinuousMap.norm_le _ hr).mpr
  intro x
  rw [ContinuousMap.sum_apply]
  by_cases h : ∃ i ∈ S, f i x ≠ 0
  · obtain ⟨i, hi, hx⟩ := h
    rw [sum_eq_single_of_mem i hi (fun j hj hji => by
      by_contra hy
      exact hji (hu j hj i hi x hy hx))]
    exact hb i x
  · push Not at h
    rwa [sum_eq_zero h, norm_zero]

private def realC (f : C(K, ℝ)) : C(K, ℂ) :=
  ⟨fun x => f x, Complex.continuous_ofReal.comp f.continuous⟩

private lemma uniform_bound (T : C(K, ℂ) →ₗ[ℂ] C(K, ℂ) →ₗ[ℂ] X)
    (hT : Continuous (fun p : C(K, ℂ) × C(K, ℂ) => T p.1 p.2)) (g : C(K, ℂ)) :
    ∃ B : ℝ, ∀ a b, ‖a‖ ≤ 2 → ‖b‖ ≤ 1 → ‖T a (b * g)‖ ≤ B := by
  obtain ⟨d, hd, h⟩ := (Metric.continuousAt_iff (a := (0, 0))).mp
    (hT.comp (show Continuous (fun p : C(K, ℂ) × C(K, ℂ) => (p.1, p.2 * g)) from
    continuous_fst.prodMk (continuous_snd.mul continuous_const))).continuousAt
      1 zero_lt_one
  let c : ℂ := (d / 3 : ℝ)
  have hc : ‖c‖ = d / 3 := by simp [c, Complex.norm_real, abs_of_pos hd]
  refine ⟨1 / (‖c‖ * ‖c‖), fun a b ha hb => ?_⟩
  have he := h (x := (c • a, c • b)) (by
    simp only [Prod.dist_eq, dist_zero_right, norm_smul, hc]
    exact max_lt (by nlinarith) (by nlinarith))
  simp only [Function.comp_apply, zero_mul, map_zero,
    dist_zero_right, map_smul, LinearMap.smul_apply, smul_mul_assoc, norm_smul] at he
  rw [le_div_iff₀ (by rw [hc]; positivity), mul_comm, mul_assoc]
  exact he.le

private lemma nonneg_bound (T : C(K, ℂ) →ₗ[ℂ] C(K, ℂ) →ₗ[ℂ] X)
    (hz : ∀ a b, a * b = 0 → T a b = 0) (ho : ∀ b, T 1 b = 0)
    (g : C(K, ℂ)) (B : ℝ) (hb : ∀ a b, ‖a‖ ≤ 2 → ‖b‖ ≤ 1 → ‖T a (b * g)‖ ≤ B)
    (f : C(K, ℝ)) (hf : ∀ x, 0 ≤ f x) : ‖T (realC f) g‖ ≤ 4 * B := by
  obtain ⟨N, hN⟩ := exists_nat_gt (‖f‖ + 1)
  let H : ℕ → C(K, ℂ) := fun i =>
    ⟨fun x => (hat (f x - i) : ℂ), by unfold hat ramp; fun_prop⟩
  let L : ℕ → C(K, ℂ) := fun i =>
    ⟨fun x => (localise (f x - i) : ℂ), by unfold localise ramp; fun_prop⟩
  have hh (i x) (h : H i x ≠ 0) : |f x - i| < 1 :=
    hat_support fun e => h (by change (hat _ : ℂ) = 0; rw [e, Complex.ofReal_zero])
  have hl (i x) (h : L i x ≠ 0) : |f x - i| < 2 :=
    loc_support fun e => h (by change (localise _ : ℂ) = 0; rw [e, Complex.ofReal_zero])
  have hsum : ∑ i ∈ range N, H i = 1 := by
    ext x
    rw [ContinuousMap.sum_apply]
    have hfx : f x ≤ ‖f‖ := (le_abs_self _).trans (f.norm_coe_le_norm x)
    have htel := sum_range_sub' (fun i : ℕ => (ramp (f x + 1 - i) : ℂ)) N
    calc
      _ = ∑ i ∈ range N, ((ramp (f x + 1 - i) : ℂ) - ramp (f x + 1 - ↑(i + 1))) := by
        apply sum_congr rfl
        intro i _
        change (hat (f x - i) : ℂ) = _
        rw [hat, Complex.ofReal_sub, sub_add_eq_add_sub, Nat.cast_add, Nat.cast_one,
          add_sub_add_right_eq_sub]
      _ = _ := by
        rw [htel]
        simp [ramp, max_eq_left (show f x + 1 - N ≤ 0 by linarith),
          min_eq_left (show 1 ≤ max 0 (f x + 1) from le_max_of_le_right (by linarith [hf x]))]
  have he (i : ℕ) : T (realC f) (H i * g) = T (L i) (H i * g) := by
    have e : (realC f - (i : ℂ) • (1 : C(K, ℂ)) - L i) * H i = 0 := by
      ext x
      rw [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
      by_cases h : H i x = 0
      · rw [h, mul_zero]
      have h' := hh i x h
      rw [ContinuousMap.sub_apply, ContinuousMap.sub_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one]
      change ((f x : ℂ) - i - (localise (f x - i) : ℂ)) * _ = 0
      simp [localise, ramp, min_eq_left (show 1 ≤ max 0 (2 - |f x - i|) from
        le_max_of_le_right (by linarith))]
    have h := hz _ _ (show (realC f - (i : ℂ) • (1 : C(K, ℂ)) - L i) * (H i * g) = 0 by
      rw [← mul_assoc, e, zero_mul])
    rwa [map_sub, LinearMap.sub_apply, map_sub, LinearMap.sub_apply, map_smul,
      LinearMap.smul_apply, ho, smul_zero, sub_zero, sub_eq_zero] at h
  have block (j : Fin 4) :
      ‖∑ i ∈ range N with residue i = j, T (L i) (H i * g)‖ ≤ B := by
    let S := (range N).filter (fun i => residue i = j)
    have hc (i) (hi : i ∈ S) (k) (hk : k ∈ S) : residue i = residue k :=
      (mem_filter.mp hi).2.trans (mem_filter.mp hk).2.symm
    have hL : ‖∑ i ∈ S, L i‖ ≤ 2 := block_bound S L 2 (by norm_num)
      (by intro i x; simpa [L, Complex.norm_real] using loc_bound (f x - i))
      (fun i hi k hk x a b => unique_index (hc i hi k hk) (hl i x a) (hl k x b))
    have hH : ‖∑ i ∈ S, H i‖ ≤ 1 := block_bound S H 1 zero_le_one
      (by intro i x; simpa [H, Complex.norm_real] using hat_bound (f x - i))
      (fun i hi k hk x a b => unique_index (hc i hi k hk)
        (lt_trans (hh i x a) one_lt_two) (lt_trans (hh k x b) one_lt_two))
    have h := hb _ _ hL hH
    rw [map_sum, LinearMap.sum_apply, sum_mul] at h
    convert h using 2
    apply sum_congr rfl
    intro i hi
    rw [map_sum]
    symm
    apply sum_eq_single_of_mem i hi
    intro k hk hki
    apply hz
    rw [← mul_assoc]
    suffices e : L i * H k = 0 by rw [e, zero_mul]
    ext x
    rw [ContinuousMap.mul_apply, ContinuousMap.zero_apply]
    by_contra hn
    exact hki (unique_index (hc k hk i hi) (lt_trans (hh k x (right_ne_zero_of_mul hn)) one_lt_two)
      (hl i x (left_ne_zero_of_mul hn)))
  have h := norm_sum_le_of_le (Finset.univ : Finset (Fin 4)) (fun j _ => block j)
  rw [sum_fiberwise, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  simp only [← he, ← map_sum, ← sum_mul, hsum, one_mul, Nat.cast_ofNat] at h
  exact h

private lemma real_vanish (T : C(K, ℂ) →ₗ[ℂ] C(K, ℂ) →ₗ[ℂ] X)
    (hT : Continuous (fun p : C(K, ℂ) × C(K, ℂ) => T p.1 p.2))
    (hz : ∀ a b, a * b = 0 → T a b = 0) (ho : ∀ b, T 1 b = 0)
    (f : C(K, ℝ)) (g : C(K, ℂ)) : T (realC f) g = 0 := by
  obtain ⟨B, hb⟩ := uniform_bound T hT g
  by_contra hn
  have hp := norm_pos_iff.mpr hn
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * B / ‖T (realC f) g‖)
  let F : C(K, ℝ) := ⟨fun x => n * (f x + ‖f‖), by fun_prop⟩
  have hf (x : K) : 0 ≤ F x := by
    have hfx : -‖f‖ ≤ f x := (abs_le.mp (f.norm_coe_le_norm x)).1
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  have he : realC F = (n : ℂ) • (realC f + (‖f‖ : ℂ) • (1 : C(K, ℂ))) := by
    ext x
    simp [F, realC, smul_eq_mul, mul_add]
  have h := nonneg_bound T hz ho g B hb F hf
  rw [he, map_smul, LinearMap.smul_apply, map_add, LinearMap.add_apply, map_smul,
    LinearMap.smul_apply, ho, smul_zero, add_zero, norm_smul, Complex.norm_natCast] at h
  exact ((div_lt_iff₀ hp).mp hn).not_ge h

private lemma vanish (T : C(K, ℂ) →ₗ[ℂ] C(K, ℂ) →ₗ[ℂ] X)
    (hT : Continuous (fun p : C(K, ℂ) × C(K, ℂ) => T p.1 p.2))
    (hz : ∀ a b, a * b = 0 → T a b = 0) (ho : ∀ b, T 1 b = 0)
    (f g : C(K, ℂ)) : T f g = 0 := by
  let a : C(K, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let b : C(K, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  have he : f = realC a + Complex.I • realC b := by
    ext x
    simpa [a, b, realC, smul_eq_mul, mul_comm] using (Complex.re_add_im (f x)).symm
  rw [he, map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
    real_vanish T hT hz ho a g, real_vanish T hT hz ho b g, smul_zero, add_zero]

end
end CK

universe u

/-- The algebra of complex-valued continuous functions on a compact space is
zero product determined. -/
theorem zeroProductDetermined_continuousMap (K : Type u) [TopologicalSpace K] [CompactSpace K] :
    ZeroProductDetermined C(K, ℂ) := by
  intro X _ _ _ T hT hz f g
  let U : C(K, ℂ) →ₗ[ℂ] C(K, ℂ) →ₗ[ℂ] X := LinearMap.mk₂ ℂ
    (fun a b => T a b - T 1 (a * b))
    (by intro a b c; rw [map_add, LinearMap.add_apply, add_mul, map_add, add_sub_add_comm])
    (by intro z a b; rw [map_smul, LinearMap.smul_apply, smul_mul_assoc, map_smul, smul_sub])
    (by intro a b c; rw [map_add, mul_add, map_add, add_sub_add_comm])
    (by intro z a b; rw [map_smul, mul_smul_comm, map_smul, smul_sub])
  have hu : Continuous (fun p : C(K, ℂ) × C(K, ℂ) => U p.1 p.2) :=
    hT.sub (hT.comp (continuous_const.prodMk (continuous_fst.mul continuous_snd)))
  have hu₀ (a b : C(K, ℂ)) (hab : a * b = 0) : U a b = 0 := by
    change T a b - T 1 (a * b) = 0
    rw [hz a b hab, hab, map_zero, sub_zero]
  have hu₁ (b : C(K, ℂ)) : U 1 b = 0 := by
    change T 1 b - T 1 (1 * b) = 0
    rw [one_mul, sub_self]
  exact sub_eq_zero.mp (CK.vanish U hu hu₀ hu₁ f g)

/-- The last assertion of Proposition 7.2. A continuous surjection from C(K)
onto the semisimple quotient suffices. -/
theorem commutes_of_continuousMap_quotient
    {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] (hop : OpenMul A)
    (q : C(K, ℂ) →ₐ[ℂ] A ⧸ Ring.jacobson A) (hq : Continuous q)
    (hs : Function.Surjective q)
    (h0 : (⨅ n : ℕ, ((Ring.jacobson A) ^ (n + 1)).topologicalClosure) = ⊥) :
    Commutes A :=
  commutes_of_residual_bot hop ((zeroProductDetermined_continuousMap K).of_surjective q hq hs) h0

/-- If the semisimple quotient is isomorphic to C(K), the intersection condition
forces commutativity. -/
theorem commutes_of_continuousMap_equiv
    {A : Type u} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A] [NormOneClass A]
    {K : Type u} [TopologicalSpace K] [CompactSpace K] (hop : OpenMul A)
    (e : (A ⧸ Ring.jacobson A) ≃A[ℂ] C(K, ℂ))
    (h0 : (⨅ n : ℕ, ((Ring.jacobson A) ^ (n + 1)).topologicalClosure) = ⊥) :
    Commutes A :=
  commutes_of_continuousMap_quotient hop e.symm.toAlgEquiv.toAlgHom e.symm.continuous
    e.symm.toAlgEquiv.surjective h0

end OpenMultiplication
