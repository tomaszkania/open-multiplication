module

public import OpenMultiplication.Separate
public import OpenMultiplication.Orbit
public import OpenMultiplication.ZeroPair

@[expose] public section

/-!
# An asymmetric zero product

The two characters of the orbit give a functional which is a simultaneous
eigenvector for the transpose left and right translations. After a rotation,
the associated cosine has strictly positive and strictly negative eigenvalues.
The square-root construction from the proof of Theorem A then suffices.
-/

open scoped ComplexConjugate
namespace OpenMultiplication
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

private theorem positive_shift {b : A} (hb : ‖b - 1‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    IsUnit (b + (r : ℂ) • (1 : A)) := by
  let c : ℂ := ↑(1 + r)
  have hc : ‖c‖ = 1+r := Complex.norm_of_nonneg (by positivity)
  have hn : c ≠ 0 := norm_pos_iff.mp (by rw [hc]; positivity)
  have hx : ‖c⁻¹ • (1-b)‖ < 1 := by
    rw [norm_smul, norm_inv, hc, norm_sub_rev, inv_mul_lt_iff₀ (by positivity : 0 < 1+r)]
    linarith
  have he : b + (r : ℂ) • (1 : A) = (algebraMap ℂ A c) * (1 - c⁻¹ • (1-b)) := by
    rw [← Algebra.smul_def, smul_sub, smul_inv_smul₀ hn]
    unfold c
    push_cast
    rw [add_smul, one_smul]
    abel
  rw [he]
  exact ((isUnit_iff_ne_zero.mpr hn).map _).mul (isUnit_one_sub_of_norm_lt_one hx)

private theorem separate_real (z w : Circle) (hne : z ≠ w) :
    ∃ α : Circle, 0 < ((α*z : Circle) : ℂ).re ∧ ((α*w : Circle) : ℂ).re < 0 := by
  let d : ℂ := (z : ℂ) - (w : ℂ)
  have hd : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h)))
  let α : Circle := ⟨conj d / (‖d‖ : ℂ), by
    change conj d / (‖d‖ : ℂ) ∈ Metric.sphere (0 : ℂ) 1
    rw [Metric.mem_sphere, dist_zero_right, norm_div, Complex.norm_conj,
      Complex.norm_real, Real.norm_of_nonneg hd.le, div_self hd.ne']⟩
  have h₁ (x : Circle) : ((α*x : Circle) : ℂ).re =
      (d.re * (x : ℂ).re + d.im * (x : ℂ).im) / ‖d‖ := by
    rw [Circle.coe_mul]
    change (conj d / (‖d‖ : ℂ) * (x : ℂ)).re = _
    rw [div_mul_eq_mul_div, Complex.div_ofReal_re, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h₂ (x : Circle) : (x : ℂ).re * (x : ℂ).re + (x : ℂ).im * (x : ℂ).im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
  have h₃ : 0 < d.re * d.re + d.im * d.im := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    positivity
  refine ⟨α, ?_, ?_⟩ <;> rw [h₁]
  · apply div_pos _ hd
    simp only [d, Complex.sub_re, Complex.sub_im] at *
    nlinarith [h₂ z, h₂ w]
  · apply div_neg_of_neg_of_pos _ hd
    simp only [d, Complex.sub_re, Complex.sub_im] at *
    nlinarith [h₂ z, h₂ w]


private theorem no_sandwich (hr : Reversible A) (f : A →L[ℂ] ℂ)
    {H : A} (hH : f H = 1) {u v : A} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : u * v = 1) (hvu : v * u = 1)
    {p q : Circle} (hp : 0 < (p : ℂ).re) (hq : (q : ℂ).re < 0)
    (hl : ∀ y, f (u * y) = (p : ℂ) * f y)
    (ht : ∀ y, f (y * u) = (q : ℂ) * f y) : False := by
  let a := (1/2 : ℂ) • (u + v)
  obtain ⟨b,he,hb⟩ := cosine_root_of_inverse u v huv hvu hu hv
  change (b+a)*(b-a) = 0 at he
  have h₁ (y : A) : f (v * y) = conj (p : ℂ) * f y := by
    apply mul_left_cancel₀ (Circle.coe_ne_zero p)
    rw [← hl, ← mul_assoc, huv, one_mul, ← mul_assoc, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  have h₂ (y : A) : f (y * v) = conj (q : ℂ) * f y := by
    apply mul_left_cancel₀ (Circle.coe_ne_zero q)
    rw [← ht, mul_assoc, hvu, mul_one, ← mul_assoc, ← Circle.coe_inv_eq_conj,
      ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
  let L := b + ((p : ℂ).re : ℂ) • (1 : A)
  let R := b + (↑(-(q : ℂ).re) : ℂ) • (1 : A)
  have hl' (y : A) : f ((b+a)*y) = f (L*y) := by
    unfold a L
    rw [add_mul, map_add, smul_mul_assoc, add_mul, map_smul, map_add, hl, h₁,
      ← add_mul, Complex.add_conj, add_mul b, smul_mul_assoc, one_mul, map_add, map_smul]
    simp only [smul_eq_mul]
    push_cast
    ring
  have hr' (y : A) : f (y*(b-a)) = f (y*R) := by
    unfold a R
    rw [mul_sub, map_sub, mul_smul_comm, mul_add, map_smul, map_add, ht, h₂,
      ← add_mul, Complex.add_conj, mul_add y, mul_smul_comm, mul_one, map_add, map_smul]
    simp only [smul_eq_mul, Complex.ofReal_neg]
    push_cast
    ring
  obtain ⟨l,hl₀⟩ := (positive_shift hb hp).exists_right_inv
  obtain ⟨r,hr₀⟩ := (positive_shift hb (neg_pos.mpr hq)).exists_left_inv
  change L * l = 1 at hl₀
  change r * R = 1 at hr₀
  have ht₀ := congrArg f (hr.sandwich he (l*H*r))
  rw [hr', mul_assoc (b+a), hl', mul_assoc (l*H), hr₀, mul_one,
    ← mul_assoc, hl₀, one_mul, hH, map_zero] at ht₀
  exact one_ne_zero ht₀


namespace GroupL1
variable {G : Type*} [Group G]

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 1200000 in
/-- Reversibility characterises commutativity of the underlying group. -/
theorem reversible_iff : Reversible (GroupL1 G) ↔ Commutes G := by
  constructor
  · intro hr x h
    by_contra hn
    obtain ⟨z,w,hne,he⟩ := separate_orbit x h hn
    obtain ⟨f,hH,hl,ht⟩ := orbit_functional x h z w he
    obtain ⟨α,hp,hq⟩ := separate_real z w hne
    let d := (masses G).δ
    let u := (α : ℂ) • d x
    let v := (↑(α⁻¹) : ℂ) • d (x⁻¹)
    have hu : ‖u‖ = 1 := by
      unfold u
      rw [norm_smul, Circle.norm_coe, one_mul]
      exact (masses G).norm_delta x
    have hv : ‖v‖ = 1 := by
      unfold v
      rw [norm_smul, Circle.norm_coe, one_mul]
      exact (masses G).norm_delta _
    apply no_sandwich hr f hH hu hv _ _ hp hq
    · intro y
      unfold u d
      rw [smul_mul_assoc, map_smul, hl, Circle.coe_mul, smul_eq_mul, mul_assoc]
    · intro y
      unfold u d
      rw [mul_smul_comm, map_smul, ht, Circle.coe_mul, smul_eq_mul, mul_assoc]
    · unfold u v
      rw [smul_mul_assoc, mul_smul_comm, ← map_mul, mul_inv_cancel, map_one,
        smul_smul, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_smul]
    · unfold u v
      rw [smul_mul_assoc, mul_smul_comm, ← map_mul, inv_mul_cancel, map_one,
        smul_smul, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_smul]
  · intro hg x y hxy
    have hcomm (g : G) : Commute ((masses G).δ g) y := by
      have ht₁ := (hasSum_delta y).mul_left ((masses G).δ g)
      have ht₂ := (hasSum_delta y).mul_right ((masses G).δ g)
      refine ht₁.unique (ht₂.congr_fun fun k => ?_)
      rw [mul_smul_comm, smul_mul_assoc, ← map_mul, ← map_mul, hg g k]
    have ht₁ := (hasSum_delta x).mul_left y
    have ht₂ := (hasSum_delta x).mul_right y
    rw [← hxy]
    refine ht₁.unique (ht₂.congr_fun fun k => ?_)
    rw [mul_smul_comm, smul_mul_assoc, (hcomm k).eq]

/-- Lemma 3.1. -/
theorem asymmetric_pair (hn : ¬ Commutes G) :
    ∃ a c : GroupL1 G, a * c = 0 ∧ c * a ≠ 0 := by
  by_contra! h
  exact hn (reversible_iff.mp h)

end GroupL1

end OpenMultiplication
