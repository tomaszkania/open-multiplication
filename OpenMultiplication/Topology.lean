module

public import OpenMultiplication.Scalar
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Products of balls and sharpness over the complex numbers

We identify the metric formulation of openness with the topological one.
The scalar calculation proves the best possible modulus for balls of
arbitrary, possibly unequal, radii.
-/

open Filter Topology

namespace OpenMultiplication

section Openness

variable {A : Type*} [NonUnitalNormedRing A]

theorem factors_iff_mem_image_ball {a b c : A} {r : ℝ} :
    Factors a b c r r ↔
      c ∈ (fun p : A × A => p.1 * p.2) '' Metric.ball (a, b) r := by
  simp only [Factors, Set.mem_image, Prod.exists, Metric.mem_ball, Prod.dist_eq,
    max_lt_iff, and_assoc]
  simp only [dist_eq_norm]

/-- At a particular pair the image of every neighbourhood contains a
neighbourhood of the product. -/
theorem atPair_iff_nhds_le {a b : A} :
    AtPair a b ↔ 𝓝 (a * b) ≤ map (fun p : A × A => p.1 * p.2) (𝓝 (a, b)) := by
  constructor
  · intro h s hs
    obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (mem_map.mp hs)
    obtain ⟨δ, hδ, ht⟩ := h ε hε
    refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, ?_⟩
    intro c hc
    rw [Metric.mem_ball, dist_eq_norm] at hc
    obtain ⟨p, hp, rfl⟩ := factors_iff_mem_image_ball.mp (ht c hc)
    exact hsub hp
  · intro h ε hε
    obtain ⟨δ, hδ, ht⟩ :=
      Metric.mem_nhds_iff.mp (h (image_mem_map (Metric.ball_mem_nhds (a, b) hε)))
    refine ⟨δ, hδ, fun c hc => factors_iff_mem_image_ball.mpr (ht ?_)⟩
    rwa [Metric.mem_ball, dist_eq_norm]

/-- Equivalence of the two definitions in the introduction. -/
theorem openMul_iff_isOpenMap :
    OpenMul A ↔ IsOpenMap (fun p : A × A => p.1 * p.2) := by
  simp only [isOpenMap_iff_nhds_le, OpenMul, Prod.forall, atPair_iff_nhds_le]

/-- Ordinary openness passes to quotients. The proof uses only the
surjectivity, continuity, openness and multiplicativity of the map. -/
theorem OpenMul.of_quotient {B : Type*} [NonUnitalNormedRing B]
    {F : Type*} [FunLike F A B] [MulHomClass F A B]
    (h : OpenMul A) (q : F) (hs : Function.Surjective q)
    (hc : Continuous q) (ho : IsOpenMap q) : OpenMul B := by
  rw [openMul_iff_isOpenMap] at h ⊢
  intro s hS
  let Q : A × A → B × B := fun p => (q p.1, q p.2)
  have hQ : Continuous Q := (hc.comp continuous_fst).prodMk (hc.comp continuous_snd)
  have he : (fun p : B × B => p.1 * p.2) '' s =
      q '' ((fun p : A × A => p.1 * p.2) '' (Q ⁻¹' s)) := by
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      obtain ⟨x, rfl⟩ := hs a
      obtain ⟨y, rfl⟩ := hs b
      exact ⟨x * y, ⟨(x, y), hab, rfl⟩, map_mul q x y⟩
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      exact ⟨Q p, hp, (map_mul q p.1 p.2).symm⟩
  rw [he]
  exact ho _ (h _ (hS.preimage hQ))

end Openness

section Scalars

/-- If the product of the moduli of two roots is strictly less than a
square, one of the roots lies in the corresponding open disc. -/
private theorem small_root (p d : ℂ) (R : ℝ) (hR : 0 < R) (hd : ‖d‖ < R * R) :
    ∃ z : ℂ, ‖z‖ < R ∧ z ^ 2 + 2 * p * z = d := by
  obtain ⟨w, hw⟩ : ∃ w : ℂ, w ^ 2 = p ^ 2 + d :=
    ⟨_, Complex.cpow_nat_inv_pow _ (by decide : (2 : ℕ) ≠ 0)⟩
  have hp : (w - p) * (-w - p) = -d := by linear_combination -hw
  by_cases h : ‖w - p‖ < R
  · exact ⟨w - p, h, by linear_combination hw⟩
  · refine ⟨-w - p, ?_, by linear_combination hw⟩
    by_contra! h'
    have hle := mul_le_mul (le_of_not_gt h) h' hR.le (norm_nonneg _)
    rw [← norm_mul, hp, norm_neg] at hle
    exact hd.not_ge hle

/-- Sharp scalar factorisation for arbitrary radii. Apply the quadratic
formula to (a + z/s)(b + z/r) = c. -/
theorem sharpMul_complex : SharpMul ℂ := by
  intro a b c r s hr hs hc
  have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hs' : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hpos := mul_pos hr hs
  have hd : ‖(c - a * b) * (r : ℂ) * (s : ℂ)‖ < r * s * (r * s) := by
    rw [norm_mul, norm_mul, Complex.norm_of_nonneg hr.le, Complex.norm_of_nonneg hs.le, mul_assoc]
    exact mul_lt_mul_of_pos_right hc hpos
  obtain ⟨z, hz, he⟩ := small_root ((a * s + b * r) / 2) _ _ hpos hd
  refine ⟨a + z / s, b + z / r, ?_, ?_, ?_⟩
  · rw [add_sub_cancel_left, norm_div, Complex.norm_of_nonneg hs.le]
    exact (div_lt_iff₀ hs).mpr hz
  · rw [add_sub_cancel_left, norm_div, Complex.norm_of_nonneg hr.le]
    exact (div_lt_iff₀ hr).mpr ((mul_comm r s) ▸ hz)
  · field_simp
    linear_combination he

/-- The scale used in Theorem C. -/
theorem complex_quarter : ScalarOpen ℂ (1 / 4) := by
  intro a b _ c hc
  apply sharpMul_complex a b c _ _ (by norm_num) (by norm_num)
  norm_num
  exact hc

/-- No larger radius at scale 1/2 is possible, already at the origin. -/
theorem complex_quarter_optimal {ρ : ℝ} (h : ScalarOpen ℂ ρ) : ρ ≤ 1 / 4 := by
  by_contra! hρ
  have hn : ‖((1 / 4 : ℝ) : ℂ)‖ = 1 / 4 := Complex.norm_of_nonneg (by norm_num)
  obtain ⟨x, y, hx, hy, hxy⟩ :=
    h 0 0 ⟨0, by simp⟩ ((1 / 4 : ℝ) : ℂ) (by rwa [zero_mul, sub_zero, hn])
  rw [sub_zero] at hx hy
  rw [← hxy, norm_mul] at hn
  have hlt := mul_lt_mul_of_le_of_lt_of_nonneg_of_pos hx.le hy (norm_nonneg y) (by norm_num)
  linarith

end Scalars
section FiniteProducts

/-- Coordinatewise multiplication on a finite product of complex lines has
the same modulus as on a single line. -/
theorem sharpMul_pi_complex (ι : Type*) [Fintype ι] : SharpMul (ι → ℂ) := by
  intro a b c r s hr hs hc
  have ht (i : ι) : Factors (a i) (b i) (c i) r s :=
    sharpMul_complex (a i) (b i) (c i) r s hr hs
      ((pi_norm_lt_iff (mul_pos hr hs)).mp hc i)
  unfold Factors at ht
  choose x y hx hy he using ht
  exact ⟨x, y, (pi_norm_lt_iff hr).mpr hx, (pi_norm_lt_iff hs).mpr hy, funext he⟩

/-- Uniform openness is invariant under Banach-algebra isomorphisms. -/
theorem UniformMul.mapEquiv {A B : Type*} [NormedRing A] [NormedRing B]
    [NormedAlgebra ℂ A] [NormedAlgebra ℂ B] (h : UniformMul A) (e : A ≃A[ℂ] B) :
    UniformMul B := by
  intro ε hε
  have hu : UniformContinuous e :=
    e.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith.uniformContinuous
  have hv : UniformContinuous e.symm :=
    e.symm.toContinuousLinearEquiv.toContinuousLinearMap.lipschitzWith.uniformContinuous
  obtain ⟨η, hη, hlu⟩ := Metric.uniformContinuous_iff.mp hu ε hε
  obtain ⟨δ, hδ, ht⟩ := h η hη
  obtain ⟨γ, hγ, hlv⟩ := Metric.uniformContinuous_iff.mp hv δ hδ
  refine ⟨γ, hγ, ?_⟩
  intro a b c hc
  rw [← dist_eq_norm] at hc
  have hw := hlv hc
  rw [map_mul, dist_eq_norm] at hw
  obtain ⟨x, y, hx, hy, he⟩ := ht _ _ _ hw
  refine ⟨e x, e y, ?_, ?_, ?_⟩
  · rw [← dist_eq_norm] at hx
    simpa only [e.apply_symm_apply, dist_eq_norm] using hlu hx
  · rw [← dist_eq_norm] at hy
    simpa only [e.apply_symm_apply, dist_eq_norm] using hlu hy
  · rw [← map_mul, he, e.apply_symm_apply]

/-- The final step of Theorem D once a finite Fourier isomorphism is given. -/
theorem uniformMul_of_finite_coordinates {ι : Type*} [Fintype ι]
    {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] (e : A ≃A[ℂ] (ι → ℂ)) :
    UniformMul A :=
  (sharpMul_pi_complex ι).uniformMul.mapEquiv e.symm

end FiniteProducts
end OpenMultiplication
