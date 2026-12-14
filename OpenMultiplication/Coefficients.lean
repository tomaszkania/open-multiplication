module

public import OpenMultiplication.Jets

@[expose] public section

/-!
# Compatible coefficient maps for Theorem G

At degree `n` we choose any representative polynomial modulo the next power.
Divisibility by `X^(n+1)` proves independence of the representative. The same
argument works in a finite initial segment or along an infinite strict chain.
-/

open Polynomial
namespace OpenMultiplication

variable {A : Type*} [Ring A] [Algebra ℂ A]

private theorem coefficient_at (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2)
    (n : ℕ) (hgen : ∀ j : ℕ, j < n+1 → p^j ∉ (RingHom.ker φ)^(j+1)) :
    ∃ D : A →ₗ[ℂ] ℂ, ∀ (x : A) (P : ℂ[X]),
      x - aeval p P ∈ (RingHom.ker φ)^(n+1) → D x = P.coeff n := by
  let I := (RingHom.ker φ)^(n+1)
  have he : ∀ a : A, ∃ P : ℂ[X], a - aeval p P ∈ I := by
    intro a
    obtain ⟨P, hP⟩ := kernel_polynomial_repr φ M hker p hp hspan a (Nat.succ_pos n)
    exact ⟨P, (mem_kernel_power φ M hker (Nat.succ_pos n) _).mp hP⟩
  choose Q hQ using he
  have coeff (x : A) (P : ℂ[X]) (hP : x - aeval p P ∈ I) :
      (Q x).coeff n = P.coeff n := by
    have h := I.sub_mem hP (hQ x)
    rw [sub_sub_sub_cancel_left, ← map_sub] at h
    have hd := (kernel_power_dvd _ p ((hker p).mp hp) (n+1) hgen (Q x - P)).mp h
    have hz := X_pow_dvd_iff.mp hd n (Nat.lt_succ_self _)
    rwa [coeff_sub, sub_eq_zero] at hz
  let D : A →ₗ[ℂ] ℂ := {
    toFun x := (Q x).coeff n
    map_add' x y := by
      rw [← coeff_add]
      apply coeff
      rw [map_add, add_sub_add_comm]
      exact I.add_mem (hQ x) (hQ y)
    map_smul' z x := by
      change (Q (z • x)).coeff n = z * (Q x).coeff n
      rw [← coeff_C_mul]
      apply coeff
      rw [map_mul, aeval_C, ← Algebra.smul_def, ← smul_sub]
      exact (I.restrictScalars ℂ).smul_mem z (hQ x)
    }
  exact ⟨D, coeff⟩

private theorem coefficients_on (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2)
    (S : Set ℕ) (hS : IsLowerSet S) (h0 : 0 ∈ S)
    (hstrict : ∀ j : ℕ, 0 < j → j ∈ S → M^j ≠ M^(j+1)) :
    ∃ D : ℕ → A →ₗ[ℂ] ℂ, D 0 = φ.toLinearMap ∧
      (∀ n ∈ S, D n p = if n = 1 then 1 else 0) ∧
      (∀ n ∈ S, D n 1 = if n = 0 then 1 else 0) ∧
      (∀ n ∈ S, ∀ x y, D n (x*y) = ∑ j ∈ Finset.range (n+1), D j x * D (n-j) y) ∧
      (∀ n ∈ S, ∀ x : A, x ∈ M^(n+1) ↔ ∀ j ≤ n, D j x = 0) := by
  have hgen (n : ℕ) (hn : n ∈ S) :
      ∀ j : ℕ, j < n+1 → p^j ∉ (RingHom.ker φ)^(j+1) :=
    kernel_nonmem φ M hker p hp hspan
      (fun j hj hj' => hstrict j hj (hS (Nat.lt_succ_iff.mp hj') hn))
  have hex (n : ℕ) : ∃ D : A →ₗ[ℂ] ℂ, n ∈ S → ∀ (x : A) (P : ℂ[X]),
      x - aeval p P ∈ (RingHom.ker φ)^(n+1) → D x = P.coeff n := by
    by_cases hn : n ∈ S
    · obtain ⟨D, hD⟩ := coefficient_at φ M hker p hp hspan n (hgen n hn)
      exact ⟨D, fun _ => hD⟩
    · exact ⟨0, fun h => (hn h).elim⟩
  choose D hD using hex
  have repr (x : A) (n : ℕ) : ∃ P : ℂ[X], x - aeval p P ∈ (RingHom.ker φ)^(n+1) := by
    obtain ⟨P, hP⟩ := kernel_polynomial_repr φ M hker p hp hspan x (Nat.succ_pos n)
    exact ⟨P, (mem_kernel_power φ M hker (Nat.succ_pos n) _).mp hP⟩
  have compat (n : ℕ) (hn : n ∈ S) {x : A} {P : ℂ[X]}
      (hP : x - aeval p P ∈ (RingHom.ker φ)^(n+1)) (j : ℕ) (hj : j ≤ n) :
      D j x = P.coeff j :=
    hD j (hS hj hn) x P (Ideal.pow_le_pow_right (Nat.succ_le_succ hj) hP)
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · apply LinearMap.ext
    intro x
    rw [hD 0 h0 x (C (φ x)) ?_, coeff_C, ite_eq_left rfl]
    · rfl
    · rw [zero_add, Submodule.pow_one, RingHom.mem_ker, map_sub, aeval_C, AlgHom.commutes,
        Algebra.algebraMap_self_apply, sub_self]
  · intro n hn
    rw [hD n hn p X ?_, coeff_X]
    · simp [eq_comm]
    · simp
  · intro n hn
    rw [hD n hn 1 1 ?_]
    · exact coeff_one
    · simp
  · intro n hn x y
    obtain ⟨P, hP⟩ := repr x n
    obtain ⟨Q, hQ⟩ := repr y n
    have hm : x*y - aeval p (P*Q) ∈ (RingHom.ker φ)^(n+1) := by
      have hh := ((RingHom.ker φ)^(n+1)).add_mem
        (Ideal.mul_mem_right y _ hP) (Ideal.mul_mem_left _ (aeval p P) hQ)
      rw [sub_mul, mul_sub, sub_add_sub_cancel, ← map_mul] at hh
      exact hh
    rw [hD n hn (x*y) (P*Q) hm, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    apply Finset.sum_congr rfl
    intro j hj
    rw [compat n hn hP j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)),
      compat n hn hQ (n-j) (Nat.sub_le _ _)]
  · intro n hn x
    obtain ⟨P, hP⟩ := repr x n
    rw [mem_kernel_power φ M hker (Nat.succ_pos n)]
    have he : x ∈ (RingHom.ker φ)^(n+1) ↔ aeval p P ∈ (RingHom.ker φ)^(n+1) := by
      constructor
      · intro hx
        have h := ((RingHom.ker φ)^(n+1)).sub_mem hx hP
        rwa [sub_sub_cancel] at h
      · intro hx
        have h := ((RingHom.ker φ)^(n+1)).add_mem hP hx
        rwa [sub_add_cancel] at h
    rw [he, kernel_power_dvd _ p ((hker p).mp hp) _ (hgen n hn), X_pow_dvd_iff]
    exact ⟨fun h j hj => (compat n hn hP j hj).trans (h j (Nat.lt_succ_iff.mpr hj)),
      fun h j hj => (compat n hn hP j (Nat.lt_succ_iff.mp hj)).symm.trans
        (h j (Nat.lt_succ_iff.mp hj))⟩

/-- The compatible coefficient functionals up to a given finite order. -/
theorem kernel_coefficients (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2)
    (N : ℕ) (hstrict : ∀ j : ℕ, 0 < j → j ≤ N → M^j ≠ M^(j+1)) :
    ∃ D : ℕ → A →ₗ[ℂ] ℂ, D 0 = φ.toLinearMap ∧
      (∀ n ≤ N, D n p = if n = 1 then 1 else 0) ∧
      (∀ n ≤ N, D n 1 = if n = 0 then 1 else 0) ∧
      (∀ n ≤ N, ∀ x y, D n (x*y) = ∑ j ∈ Finset.range (n+1), D j x * D (n-j) y) ∧
      (∀ n ≤ N, ∀ x : A, x ∈ M^(n+1) ↔ ∀ j ≤ n, D j x = 0) :=
  coefficients_on φ M hker p hp hspan (Set.Iic N) (IsLowerSet.Iic N) (Nat.zero_le _) hstrict

/-- The compatible coefficient functionals in the absence of stabilisation. -/
theorem kernel_coefficients_all (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2)
    (hstrict : ∀ j : ℕ, 0 < j → M^j ≠ M^(j+1)) :
    ∃ D : ℕ → A →ₗ[ℂ] ℂ, D 0 = φ.toLinearMap ∧
      (∀ n, D n p = if n = 1 then 1 else 0) ∧
      (∀ n, D n 1 = if n = 0 then 1 else 0) ∧
      (∀ n x y, D n (x*y) = ∑ j ∈ Finset.range (n+1), D j x * D (n-j) y) ∧
      (∀ n (x : A), x ∈ M^(n+1) ↔ ∀ j ≤ n, D j x = 0) := by
  simpa only [Set.mem_univ, forall_const] using
    coefficients_on φ M hker p hp hspan Set.univ isLowerSet_univ (Set.mem_univ _)
      (fun j hj _ => hstrict j hj)

end OpenMultiplication
