module

public import OpenMultiplication.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

@[expose] public section

/-! Finite weighted bounds for the coefficient maps of a character kernel. -/

namespace OpenMultiplication

open Finset
variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
variable (D : ℕ → A →ₗ[ℂ] ℂ) (r : ℝ)

/-- The weighted sum of absolute coefficients up to and including degree n. -/
noncomputable def trunc (n : ℕ) (x : A) : ℝ :=
  ∑ j ∈ range (n+1), ‖D j x‖ * r^j

theorem trunc_smul (n : ℕ) (t : ℂ) (x : A) :
    trunc D r n (t • x) = ‖t‖ * trunc D r n x := by
  simp only [trunc, map_smul, norm_smul, mul_assoc, mul_sum]

theorem trunc_nonneg (hr : 0 < r) (n : ℕ) (x : A) : 0 ≤ trunc D r n x :=
  sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (pow_nonneg hr.le _)

theorem trunc_add (hr : 0 < r) (n : ℕ) (x y : A) :
    trunc D r n (x+y) ≤ trunc D r n x + trunc D r n y := by
  unfold trunc
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [map_add, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr.le _)

theorem trunc_sub (hr : 0 < r) (n : ℕ) (x y : A) :
    trunc D r n (x-y) ≤ trunc D r n x + trunc D r n y := by
  unfold trunc
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [map_sub, ← add_mul]
    exact mul_le_mul_of_nonneg_right (norm_sub_le _ _) (pow_nonneg hr.le _)

private theorem triangle_bound (a b : ℕ → ℝ) (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (m n : ℕ) (hbnd : ∀ j k, j+k ≤ m → a j * b k ≠ 0 → j ≤ n ∧ k ≤ n) :
    (∑ i ∈ range (m+1), ∑ j ∈ range (i+1), a j * b (i-j)) ≤
      (∑ j ∈ range (n+1), a j) * ∑ k ∈ range (n+1), b k := by
  let T := ((range (n+1)) ×ˢ (range (n+1))).filter fun p => p.1 + p.2 ≤ m
  rw [sum_sigma' (σ := fun _ => ℕ), sum_mul_sum, ← sum_product']
  apply le_trans (b := ∑ p ∈ T, a p.1 * b p.2)
  · apply le_of_eq
    refine sum_bij_ne_zero (fun p _ _ => (p.2, p.1 - p.2)) ?_ ?_ ?_ (fun _ _ _ => rfl)
    · rintro ⟨i,j⟩ hij hn
      simp only [mem_sigma, mem_range] at hij
      obtain ⟨hj,hk⟩ := hbnd j (i-j) (by omega) hn
      simp only [T, mem_filter, mem_product, mem_range]
      omega
    · rintro ⟨i,j⟩ hij _ ⟨k,l⟩ hkl _ he
      simp only [mem_sigma, mem_range] at hij hkl
      simp only [Prod.mk.injEq] at he
      have h₁ : i = k := by omega
      have h₂ : j = l := by omega
      subst k l
      rfl
    · rintro ⟨j,k⟩ hjk hn
      simp only [T, mem_filter, mem_product, mem_range] at hjk
      refine ⟨⟨j+k,j⟩, ?_, ?_, ?_⟩
      · simp only [mem_sigma, mem_range]; omega
      · simpa using hn
      · simp
  · exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ =>
      mul_nonneg (ha _) (hb _)

private theorem trunc_bound (hr : 0 < r) (m n : ℕ) (x y : A)
    (hmul : ∀ i ≤ m, D i (x*y) = ∑ j ∈ range (i+1), D j x * D (i-j) y)
    (hbnd : ∀ j k, j+k ≤ m → (‖D j x‖ * r^j) * (‖D k y‖ * r^k) ≠ 0 → j ≤ n ∧ k ≤ n) :
    trunc D r m (x*y) ≤ trunc D r n x * trunc D r n y := by
  refine le_trans ?_ (triangle_bound (fun j => ‖D j x‖ * r^j) (fun k => ‖D k y‖ * r^k)
    (fun _ => by positivity) (fun _ => by positivity) m n hbnd)
  apply sum_le_sum
  intro i hi
  rw [hmul i (Nat.le_of_lt_succ (mem_range.mp hi))]
  refine (mul_le_mul_of_nonneg_right (norm_sum_le _ _) (pow_nonneg hr.le _)).trans ?_
  rw [sum_mul]
  apply sum_le_sum
  intro j hj
  rw [norm_mul, mul_mul_mul_comm (‖D j x‖) (r^j), ← pow_add,
    Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hj))]

theorem trunc_mul (hr : 0 < r) (n : ℕ) (x y : A)
    (hmul : ∀ i ≤ n, D i (x*y) = ∑ j ∈ range (i+1), D j x * D (i-j) y) :
    trunc D r n (x*y) ≤ trunc D r n x * trunc D r n y :=
  trunc_bound D r hr n n x y hmul fun _ _ _ _ => by omega

theorem trunc_mul_succ (hr : 0 < r) (n : ℕ) (x y : A)
    (hx : D 0 x = 0) (hy : D 0 y = 0)
    (hmul : ∀ i ≤ n+1, D i (x*y) = ∑ j ∈ range (i+1), D j x * D (i-j) y) :
    trunc D r (n+1) (x*y) ≤ trunc D r n x * trunc D r n y := by
  apply trunc_bound D r hr _ _ x y hmul
  intro j k hjk hn
  have hj : j ≠ 0 := by intro h; simp [h, hx] at hn
  have hk : k ≠ 0 := by intro h; simp [h, hy] at hn
  omega

end OpenMultiplication
