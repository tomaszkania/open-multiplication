module

public import OpenMultiplication.Prelim
public import OpenMultiplication.SeriesBound
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# A finite-sum proof of stabilisation in Theorem G

If `u` is right invertible near `p`, choose `y` with `u*y=1`. Then
`(p-u)*y=p*y-1`. Its constant coefficient is minus one and its positive
coefficients are those of `y`, shifted by one. Writing `Tₙ` for the
truncated weighted sum, we obtain
`1 + r Tₙ(y) ≤ r Tₙ₊₁(y)`. This contradicts boundedness in `n`.
Thus neither a limiting power series nor Rouché's theorem is required.
-/

open Finset
namespace OpenMultiplication

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

private theorem shift_trunc (p : A) (D : ℕ → A →ₗ[ℂ] ℂ)
    (hp : ∀ n, D n p = if n = 1 then 1 else 0)
    (h1 : ∀ n, D n 1 = if n = 0 then 1 else 0)
    (hmul : ∀ n x y, D n (x*y) = ∑ j ∈ range (n+1), D j x * D (n-j) y)
    (r : ℝ) (n : ℕ) (y : A) :
    trunc D r (n+1) (p*y-1) = 1 + r * trunc D r n y := by
  have hc : D 0 (p*y-1) = -1 := by simp [map_sub, hmul, hp, h1]
  have hs (j : ℕ) : D (j+1) (p*y-1) = D j y := by
    rw [map_sub, hmul, h1, Finset.sum_eq_single 1]
    · simp [hp]
    · intro k _ hne
      simp [hp, hne]
    · simp
  unfold trunc
  rw [sum_range_succ', hc, norm_neg, norm_one, pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [hs, pow_succ, ← mul_assoc, mul_comm]

/-- An infinite family of bounded jets with the indicated uniform summability
cannot coexist with open multiplication. -/
theorem no_infinite_jets [NormOneClass A] (p : A) (D : ℕ → A →ₗ[ℂ] ℂ)
    (hp : ∀ n, D n p = if n = 1 then 1 else 0)
    (h1 : ∀ n, D n 1 = if n = 0 then 1 else 0)
    (hmul : ∀ n x y, D n (x*y) = ∑ j ∈ range (n+1), D j x * D (n-j) y)
    (r C : ℝ) (hr : 0 < r) (hC : 0 < C)
    (hbound : ∀ n x, trunc D r n x ≤ C * ‖x‖) (hop : OpenMul A) : False := by
  have hd := dense_right_of_zero_open (A := A) (fun a => hop a 0)
  obtain ⟨u, hu, y, huy⟩ := Metric.dense_iff.mp hd p (r / C) (div_pos hr hC)
  rw [Metric.mem_ball, dist_comm, dist_eq_norm, lt_div_iff₀ hC, mul_comm] at hu
  have step (n : ℕ) : 1 + r * trunc D r n y ≤ r * trunc D r (n+1) y := by
    rw [← shift_trunc p D hp h1 hmul, ← huy, ← sub_mul]
    exact (trunc_mul D r hr (n+1) (p-u) y (fun i _ => hmul i _ _)).trans
      (mul_le_mul_of_nonneg_right ((hbound _ _).trans hu.le) (trunc_nonneg D r hr _ y))
  have hg (n : ℕ) : (n : ℝ) ≤ r * trunc D r n y := by
    induction n with
    | zero => rw [Nat.cast_zero]; exact mul_nonneg hr.le (trunc_nonneg D r hr _ y)
    | succ n ih =>
      rw [Nat.cast_succ, add_comm]
      exact (add_le_add_right ih 1).trans (step n)
  obtain ⟨n, hn⟩ := exists_nat_gt (r * (C * ‖y‖))
  exact hn.not_ge ((hg n).trans (mul_le_mul_of_nonneg_left (hbound n y) hr.le))

end OpenMultiplication
