module

public import OpenMultiplication.Kernels
public import OpenMultiplication.SeriesBound
public import OpenMultiplication.Coefficients

@[expose] public section

/-!
# Uniform estimates for the coefficient maps

We estimate the weighted sums of the coefficient moduli directly. For small
positive r the bound on the kernel is preserved by passing from order n to
order n+1, since both factors of the quadratic terms have zero constant term.
-/
namespace OpenMultiplication

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

private theorem trunc_linear (D : ℕ → A →ₗ[ℂ] ℂ) (r : ℝ) (n : ℕ)
    (M : Submodule ℂ A) {S : ℝ} (h : ∀ x ∈ M, ‖x‖ ≤ 1 → trunc D r n x ≤ S) :
    ∀ x ∈ M, trunc D r n x ≤ S * ‖x‖ := by
  intro x hx
  by_cases hx' : x = 0
  · simp [hx', trunc]
  have hpos := norm_pos_iff.mpr hx'
  have hn := h _ (M.smul_mem (‖x‖:ℂ)⁻¹ hx) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
      inv_mul_cancel₀ hpos.ne'])
  rw [trunc_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos,
    inv_mul_le_iff₀ hpos, mul_comm ‖x‖] at hn
  exact hn

private theorem trunc_p (D : ℕ → A →ₗ[ℂ] ℂ) (r : ℝ) (n : ℕ)
    (p : A) (hp : ∀ j ≤ n+1, D j p = if j = 1 then 1 else 0) :
    trunc D r (n+1) p = r := by
  unfold trunc
  rw [Finset.sum_eq_single 1]
  · simp [hp 1 (by omega)]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    simp [hp j (by omega), hne]
  · simp

private theorem trunc_one (D : ℕ → A →ₗ[ℂ] ℂ) (r : ℝ) (n : ℕ)
    (h1 : ∀ j ≤ n, D j 1 = if j = 0 then 1 else 0) :
    trunc D r n 1 = 1 := by
  unfold trunc
  rw [Finset.sum_eq_single 0]
  · simp [h1 0 (Nat.zero_le _)]
  · intro j hj hne
    rw [Finset.mem_range] at hj
    simp [h1 j (by omega), hne]
  · simp

private theorem trunc_on_kernel
    (M : Submodule ℂ A) (p : A) (hp : p ∈ M) (B L : ℝ) (hB : 0 < B) (hL : 0 < L)
    (hpL : ‖p‖ ≤ L)
    (hred : ∀ z ∈ M, ‖z‖ ≤ 1 →
      ∃ (t u : ℂ) (x y : A), x ∈ M ∧ y ∈ M ∧ ‖x‖ ≤ L ∧ ‖y‖ ≤ L ∧
        ‖t‖ ≤ B ∧ ‖u‖ ≤ B ∧ z = t • p + u • (x*y - p*p))
    (S r : ℝ) (hS : 0 < S) (hr : 0 < r)
    (hsmall : B * r + B * (S*L*(S*L) + S*L*(S*L)) ≤ S)
    (D : ℕ → A →ₗ[ℂ] ℂ) (h0 : ∀ z ∈ M, D 0 z = 0)
    (N : ℕ) (hdp : ∀ j ≤ N, D j p = if j = 1 then 1 else 0)
    (hmul : ∀ j ≤ N, ∀ x y, D j (x*y) = ∑ i ∈ Finset.range (j+1), D i x * D (j-i) y) :
    ∀ x ∈ M, trunc D r N x ≤ S * ‖x‖ := by
  induction N with
  | zero =>
    intro x hx
    simpa [trunc, h0 x hx] using mul_nonneg hS.le (norm_nonneg x)
  | succ n ih =>
    specialize ih (fun j hj => hdp j (by omega)) (fun j hj => hmul j (by omega))
    have hprod {x y : A} (hx : x ∈ M) (hy : y ∈ M) (hxL : ‖x‖ ≤ L) (hyL : ‖y‖ ≤ L) :
        trunc D r (n+1) (x*y) ≤ S*L*(S*L) := by
      apply (trunc_mul_succ D r hr n x y (h0 x hx) (h0 y hy)
        (fun i hi => hmul i hi x y)).trans
      exact mul_le_mul ((ih x hx).trans (mul_le_mul_of_nonneg_left hxL hS.le))
        ((ih y hy).trans (mul_le_mul_of_nonneg_left hyL hS.le))
        (trunc_nonneg D r hr n y) (by positivity)
    apply trunc_linear D r _ M
    intro z hz hzn
    obtain ⟨t,u,x,y,hx,hy,hxL,hyL,ht,hu,rfl⟩ := hred z hz hzn
    apply (trunc_add D r hr _ _ _).trans
    rw [trunc_smul, trunc_smul, trunc_p D r n p hdp]
    exact (add_le_add (mul_le_mul_of_nonneg_right ht hr.le)
      (mul_le_mul hu ((trunc_sub D r hr _ _ _).trans (add_le_add (hprod hx hy hxL hyL)
        (hprod hp hp hpL hpL))) (trunc_nonneg D r hr _ _) hB.le)).trans hsmall

variable [NormOneClass A] [CompleteSpace A]

/-- Quantitative control of every finite collection of coefficient maps.
The radius and bound depend only on the reduction in the character kernel. -/
theorem kernel_jet_growth (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0)
    (p : A) (hp : p ∈ M) (B L : ℝ) (hB : 0 < B) (hL : 0 < L)
    (hpL : ‖p‖ ≤ L)
    (hred : ∀ z ∈ M, ‖z‖ ≤ 1 →
      ∃ (t u : ℂ) (x y : A), x ∈ M ∧ y ∈ M ∧ ‖x‖ ≤ L ∧ ‖y‖ ≤ L ∧
        ‖t‖ ≤ B ∧ ‖u‖ ≤ B ∧ z = t • p + u • (x*y - p*p)) :
    ∃ r C : ℝ, 0 < r ∧ 0 < C ∧ ∀ (D : ℕ → A →ₗ[ℂ] ℂ) (N : ℕ),
      D 0 = φ.toLinearMap →
      (∀ j ≤ N, D j p = if j = 1 then 1 else 0) →
      (∀ j ≤ N, D j 1 = if j = 0 then 1 else 0) →
      (∀ j ≤ N, ∀ x y, D j (x*y) = ∑ i ∈ Finset.range (j+1), D i x * D (j-i) y) →
      ∀ x : A, trunc D r N x ≤ C * ‖x‖ := by
  obtain ⟨S,hS,hS'⟩ := exists_pos_mul_lt (show (0:ℝ) < 1 / 2 by norm_num) (2*B*L*L)
  obtain ⟨r,hr,hr'⟩ := exists_pos_mul_lt (half_pos hS) B
  have hsmall : B * r + B * (S*L*(S*L) + S*L*(S*L)) ≤ S := by
    linarith only [hr', mul_lt_mul_of_pos_right hS' hS]
  refine ⟨r, 1 + 2*S, hr, by positivity, ?_⟩
  intro D N h0 hdp h1 hmul x
  have hk := trunc_on_kernel M p hp B L hB hL hpL hred S r hS hr hsmall D
    (by intro z hz; rw [h0]; exact (hker z).mp hz) N hdp hmul
  have hc : ‖φ x‖ ≤ ‖x‖ := spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum φ x)
  have hz : x - φ x • (1:A) ∈ M := by rw [hker]; simp
  have hzn : ‖x - φ x • (1:A)‖ ≤ 2*‖x‖ := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul, norm_one, mul_one]
    linarith
  have b := trunc_add D r hr N (x - φ x • (1:A)) (φ x • (1:A))
  rw [sub_add_cancel, trunc_smul, trunc_one D r N h1, mul_one] at b
  linarith only [b, hc, (hk _ hz).trans (mul_le_mul_of_nonneg_left hzn hS.le)]

omit [NormOneClass A] [CompleteSpace A] in
/-- Each kernel described by finitely many such coefficients is closed. -/
theorem closed_of_jet_bound (M : Submodule ℂ A) (D : ℕ → A →ₗ[ℂ] ℂ) (N : ℕ)
    (r C : ℝ) (hr : 0 < r) (hbound : ∀ x, trunc D r N x ≤ C * ‖x‖)
    (hzero : ∀ x, x ∈ M ↔ ∀ j ≤ N, D j x = 0) : IsClosed (M : Set A) := by
  have hd (j : ℕ) (hj : j ≤ N) : Continuous (D j) := by
    refine (AddMonoidHomClass.lipschitz_of_bound (D j) (C / r^j) ?_).continuous
    intro x
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hr j)]
    apply le_trans _ (hbound x)
    exact Finset.single_le_sum (f := fun i => ‖D i x‖ * r^i) (fun _ _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj))
  have heq : (M : Set A) = ⋂ j, ⋂ (_ : j ≤ N), {x | D j x = 0} := by
    ext x
    simp [hzero]
  rw [heq]
  exact isClosed_iInter (fun j => isClosed_iInter fun hj =>
    isClosed_eq (hd j hj) continuous_const)

end OpenMultiplication
