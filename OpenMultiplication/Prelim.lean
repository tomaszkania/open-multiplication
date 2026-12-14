module

public import OpenMultiplication.Defs
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Consequences of openness at zero-product pairs

Proposition 2.1. The perturbing scalar need only be non-zero and small.
For the local assertion we use the closed set of commuting pairs, avoiding
any choice of sequences.
-/

namespace OpenMultiplication

section Algebraic

variable {A : Type*} [Ring A]

/-- Every mixed product between the two factors of a zero product vanishes. -/
theorem Reversible.sandwich (h : Reversible A) {a b : A} (hab : a * b = 0)
    (z : A) : a * z * b = 0 := by
  rw [mul_assoc]
  apply h
  rw [mul_assoc, h a b hab, mul_zero]

/-- Every idempotent of a reversible ring is central. -/
theorem Reversible.central_idempotent (h : Reversible A) {e : A}
    (he : IsIdempotentElem e) (x : A) : e * x = x * e := by
  have hl := h.sandwich (a := e) (b := 1 - e) (by rw [mul_sub, mul_one, he.eq, sub_self]) x
  have hr := h.sandwich (a := 1 - e) (b := e) (by rw [sub_mul, one_mul, he.eq, sub_self]) x
  rw [mul_sub, mul_one] at hl
  rw [sub_mul, one_mul, sub_mul] at hr
  exact (sub_eq_zero.mp hl).trans (sub_eq_zero.mp hr).symm

end Algebraic

section Normed

variable {A : Type*} [NormedRing A]

/-- The density of the units implies direct finiteness. -/
theorem directlyFinite_of_dense [CompleteSpace A] (hd : Dense {a : A | IsUnit a}) :
    DirectlyFinite A := by
  intro x y hxy
  have ho : IsOpen {z : A | IsUnit (x * z)} :=
    Units.isOpen.preimage (continuous_const.mul continuous_id)
  obtain ⟨z, hz, hxz⟩ := hd.exists_mem_open ho ⟨y, show IsUnit (x * y) by rw [hxy]; exact isUnit_one⟩
  change IsUnit z at hz
  change IsUnit (x * z) at hxz
  obtain ⟨w, hw⟩ := hz.exists_right_inv
  obtain ⟨v, hv⟩ := hxz.exists_left_inv
  have hvx : v * x = w := left_inv_eq_right_inv (by rw [mul_assoc, hv]) hw
  have hinv : (z * v) * x = 1 := by rw [mul_assoc, hvx, hw]
  rwa [← left_inv_eq_right_inv hinv hxy]

variable [NormedAlgebra ℂ A] [NormOneClass A]

/-- At a zero-product pair, find arbitrarily close factors with product a
non-zero scalar multiple of the identity. -/
theorem scalar_factors {a b : A} (hab : a * b = 0) (hop : AtPair a b)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℂ, t ≠ 0 ∧ Factors a b (t • (1 : A)) ε ε := by
  obtain ⟨δ, hδ, h⟩ := hop ε hε
  obtain ⟨r, hr, hrδ⟩ := exists_between hδ
  refine ⟨r, Complex.ofReal_ne_zero.mpr hr.ne', h _ ?_⟩
  rw [hab, sub_zero, norm_smul, norm_one, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hr]
  exact hrδ

/-- Proposition 2.1(i). The reverse product is zero at any zero-product
pair at which multiplication is open, assuming direct finiteness. -/
theorem reverse_zero_of_atPair (hf : DirectlyFinite A) {a b : A}
    (hab : a * b = 0) (hop : AtPair a b) : b * a = 0 := by
  have hc : IsClosed {p : A × A | p.1 * p.2 = p.2 * p.1} :=
    isClosed_eq (continuous_fst.mul continuous_snd) (continuous_snd.mul continuous_fst)
  suffices hh : a * b = b * a from hh.symm.trans hab
  apply hc.closure_subset (a := (a, b))
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨t, ht, x, y, hx, hy, hxy⟩ := scalar_factors hab hop hε
  refine ⟨(x, y), ?_, ?_⟩
  · have h₁ : (t⁻¹ • x) * y = 1 := by rw [smul_mul_assoc, hxy, inv_smul_smul₀ ht]
    have h₂ := hf _ _ h₁
    rw [mul_smul_comm] at h₂
    change x * y = y * x
    rw [hxy, ← h₂, smul_inv_smul₀ ht]
  · rw [dist_comm, Prod.dist_eq]
    exact max_lt (by rwa [dist_eq_norm]) (by rwa [dist_eq_norm])

/-- Openness at the pairs with zero second coordinate implies density of the
right invertibles. -/
theorem dense_right_of_zero_open (h : ∀ a : A, AtPair a 0) :
    Dense {x : A | ∃ y, x * y = 1} := by
  refine Metric.dense_iff.mpr ?_
  intro a ε hε
  obtain ⟨t, ht, x, y, hx, _, hxy⟩ := scalar_factors (mul_zero a) (h a) hε
  refine ⟨x, by rwa [Metric.mem_ball, dist_eq_norm], t⁻¹ • y, ?_⟩
  rw [mul_smul_comm, hxy, inv_smul_smul₀ ht]

/-- The corresponding statement for left invertibles. -/
theorem dense_left_of_zero_open (h : ∀ b : A, AtPair 0 b) :
    Dense {y : A | ∃ x, x * y = 1} := by
  refine Metric.dense_iff.mpr ?_
  intro b ε hε
  obtain ⟨t, ht, x, y, _, hy, hxy⟩ := scalar_factors (zero_mul b) (h b) hε
  refine ⟨y, by rwa [Metric.mem_ball, dist_eq_norm], t⁻¹ • x, ?_⟩
  rw [smul_mul_assoc, hxy, inv_smul_smul₀ ht]

variable [CompleteSpace A]

/-- Proposition 2.1(ii). Every neighbourhood of a right invertible contains a
left invertible that still has a right inverse. -/
theorem dense_of_zero_open (h : ∀ a b : A, a * b = 0 → AtPair a b) :
    Dense {a : A | IsUnit a} := by
  have hr := dense_right_of_zero_open fun a => h a 0 (mul_zero a)
  have hl := dense_left_of_zero_open fun b => h 0 b (zero_mul b)
  refine Metric.dense_iff.mpr ?_
  intro a ε hε
  obtain ⟨x, hx, y, hxy⟩ := Metric.dense_iff.mp hr a ε hε
  have ho : IsOpen {z : A | IsUnit (z * y)} :=
    Units.isOpen.preimage (continuous_id.mul continuous_const)
  obtain ⟨z, ⟨u, hu⟩, hz, hzy⟩ :=
    hl.exists_mem_open (Metric.isOpen_ball.inter ho)
      ⟨x, hx, show IsUnit (x * y) by rw [hxy]; exact isUnit_one⟩
  change IsUnit (z * y) at hzy
  obtain ⟨v, hv⟩ := hzy.exists_right_inv
  have hzv : z * (y * v) = 1 := by rw [← mul_assoc, hv]
  refine ⟨z, hz, isUnit_iff_exists.mpr ⟨u, ?_, hu⟩⟩
  rwa [left_inv_eq_right_inv hu hzv]

theorem directlyFinite_of_zero_open (h : ∀ a b : A, a * b = 0 → AtPair a b) :
    DirectlyFinite A :=
  directlyFinite_of_dense (dense_of_zero_open h)

/-- Proposition 2.1(ii), reversibility. -/
theorem reversible_of_zero_open (h : ∀ a b : A, a * b = 0 → AtPair a b) :
    Reversible A :=
  fun a b hab => reverse_zero_of_atPair (directlyFinite_of_zero_open h) hab (h a b hab)

/-- All conclusions of Proposition 2.1(ii). -/
theorem proposition_2_1_ii (h : ∀ a b : A, a * b = 0 → AtPair a b) :
    Dense {a : A | IsUnit a} ∧ DirectlyFinite A ∧ Reversible A ∧
    (∀ e : A, IsIdempotentElem e → ∀ x : A, e * x = x * e) ∧
    (∀ a b : A, a * b = 0 → ∀ z : A, a * z * b = 0) := by
  have hr := reversible_of_zero_open h
  exact ⟨dense_of_zero_open h, directlyFinite_of_zero_open h, hr,
    fun _ => hr.central_idempotent, fun _ _ => hr.sandwich⟩

end Normed
end OpenMultiplication
