module

public import OpenMultiplication.Defs
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Algebraic quotients of character kernels (Theorem G)

All powers are algebraic. The submodule `M` is the kernel of `φ` regarded as
a complex vector space, and `RingHom.ker φ` is the same kernel as a two-sided
ideal. The two ways of taking positive powers have identical underlying sets.
-/

open Polynomial
namespace OpenMultiplication

variable {A : Type*} [Ring A] [Algebra ℂ A]

/-- Passing between powers of the complex submodule and of the ring ideal. -/
theorem mem_kernel_power (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) {n : ℕ} (hn : 0 < n) (x : A) :
    x ∈ M^n ↔ x ∈ (RingHom.ker φ)^n := by
  have he : M = (RingHom.ker φ).restrictScalars ℂ :=
    Submodule.ext fun x => (hker x).trans RingHom.mem_ker.symm
  rw [he, ← Submodule.restrictScalars_pow hn.ne']
  rfl

/-- Each layer of the filtration is spanned by the corresponding power of `p`. -/
theorem kernel_layer_span (M : Submodule ℂ A) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2)
    {n : ℕ} (hn : 0 < n) (x : A) (hx : x ∈ M^n) :
    ∃ z : ℂ, x - z • p^n ∈ M^(n+1) := by
  induction n, hn using Nat.le_induction generalizing x with
  | base =>
    rw [pow_one] at hx
    rw [pow_one]
    exact hspan x hx
  | succ n hn ih =>
    rw [pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro a ha b hb
      obtain ⟨z, hz⟩ := ih a ha
      obtain ⟨w, hw⟩ := hspan b hb
      have h₁ : (a - z • p^n) * b ∈ M^(n+1+1) := by
        rw [pow_succ]
        exact Submodule.mul_mem_mul hz hb
      have h₂ : (z • p^n) * (b - w • p) ∈ M^(n+1+1) := by
        rw [show n+1+1 = n+2 by rfl, pow_add]
        exact Submodule.mul_mem_mul ((M^n).smul_mem z (M.pow_mem_pow hp n)) hw
      refine ⟨z*w, ?_⟩
      have h := (M^(n+1+1)).add_mem h₁ h₂
      rw [sub_mul, mul_sub, sub_add_sub_cancel, smul_mul_smul_comm, ← pow_succ] at h
      exact h
    · rintro a b ⟨z,hz⟩ ⟨w,hw⟩
      refine ⟨z+w, ?_⟩
      rw [add_smul, add_sub_add_comm]
      exact (M^(n+1+1)).add_mem hz hw

/-- Every class modulo a positive power is represented by a polynomial in `p`. -/
theorem kernel_polynomial_repr (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2) (a : A) {n : ℕ} (hn : 0 < n) :
    ∃ P : ℂ[X], a - aeval p P ∈ M^n := by
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨C (φ a), ?_⟩
    rw [pow_one, aeval_C, hker, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply,
      sub_self]
  | succ n hn ih =>
    obtain ⟨P, hP⟩ := ih
    obtain ⟨z, hz⟩ := kernel_layer_span M p hp hspan hn _ hP
    refine ⟨P + C z * X^n, ?_⟩
    rw [map_add, map_mul, aeval_C, aeval_X_pow, ← Algebra.smul_def, ← sub_sub]
    exact hz

/-- Algebraic commutator containment even before proving stabilisation. -/
theorem kernel_commutator_pow (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2) (a b : A) {n : ℕ} (hn : 0 < n) :
    a * b - b * a ∈ M^n := by
  let I := (RingHom.ker φ)^n
  obtain ⟨P, hP⟩ := kernel_polynomial_repr φ M hker p hp hspan a hn
  obtain ⟨Q, hQ⟩ := kernel_polynomial_repr φ M hker p hp hspan b hn
  have h₁ : Ideal.Quotient.mk I a = Ideal.Quotient.mk I (aeval p P) :=
    Ideal.Quotient.eq.mpr ((mem_kernel_power φ M hker hn _).mp hP)
  have h₂ : Ideal.Quotient.mk I b = Ideal.Quotient.mk I (aeval p Q) :=
    Ideal.Quotient.eq.mpr ((mem_kernel_power φ M hker hn _).mp hQ)
  rw [mem_kernel_power φ M hker hn, ← Ideal.Quotient.eq, map_mul, map_mul, h₁, h₂]
  exact ((Commute.all P Q).map (aeval p)).map (Ideal.Quotient.mk I)

theorem kernel_nonmem (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2)
    {n : ℕ} (hstrict : ∀ j : ℕ, 0 < j → j < n → M ^ j ≠ M ^ (j+1))
    (j : ℕ) (hj : j < n) : p^j ∉ (RingHom.ker φ)^(j+1) := by
  rw [← mem_kernel_power φ M hker (Nat.succ_pos j)]
  by_cases hj0 : j = 0
  · subst j
    rw [pow_zero, pow_one, hker, map_one]
    exact one_ne_zero
  have hj' := Nat.pos_of_ne_zero hj0
  intro h
  apply hstrict j hj' hj
  apply le_antisymm
  · intro x hx
    obtain ⟨z, hz⟩ := kernel_layer_span M p hp hspan hj' x hx
    have e := (M ^ (j+1)).add_mem hz ((M ^ (j+1)).smul_mem z h)
    rwa [sub_add_cancel] at e
  · intro x hx
    exact (mem_kernel_power φ M hker hj' x).mpr
      (Ideal.pow_le_pow_right (Nat.le_succ j)
        ((mem_kernel_power φ M hker (Nat.succ_pos j) x).mp hx))

/-- If the layer generators are non-zero up to order `n-1`, the sole relation
on the polynomial generator modulo the `n`th power is divisibility by `X^n`. -/
theorem kernel_power_dvd (I : Ideal A) [I.IsTwoSided] (p : A) (hp : p ∈ I)
    (n : ℕ) (hgen : ∀ j : ℕ, j < n → p^j ∉ I^(j+1)) (P : ℂ[X]) :
    aeval p P ∈ I^n ↔ X^n ∣ P := by
  refine ⟨?_, ?_⟩
  · induction n generalizing P with
    | zero => intro; rw [pow_zero]; exact one_dvd _
    | succ n ih =>
      intro hP
      obtain ⟨Q, rfl⟩ := ih (fun j hj => hgen j (Nat.lt_succ_of_lt hj)) P
        (Ideal.pow_le_pow_right (Nat.le_succ n) hP)
      rw [map_mul, aeval_X_pow] at hP
      have hQ : aeval p Q = p * aeval p Q.divX + algebraMap ℂ A (Q.coeff 0) := by
        have h := congrArg (aeval p) Q.X_mul_divX_add
        rw [map_add, map_mul, aeval_X, aeval_C] at h
        exact h.symm
      have hzero : Q.coeff 0 = 0 := by
        by_contra hn
        rw [hQ, mul_add, ← mul_assoc, ← pow_succ, ← Algebra.commutes, ← Algebra.smul_def] at hP
        have hm : p^(n+1) * aeval p Q.divX ∈ I^(n+1) :=
          Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _)
        have hsc := (I^(n+1)).sub_mem hP hm
        rw [add_sub_cancel_left] at hsc
        apply hgen n (Nat.lt_succ_self _)
        exact ((I^(n+1)).smul_mem_iff hn).mp hsc
      rw [pow_succ]
      exact mul_dvd_mul_left _ (X_dvd_iff.mpr hzero)
  · rintro ⟨Q, rfl⟩
    rw [map_mul, aeval_X_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _)

/-- The algebraic isomorphism in Theorem G. It holds at every positive order
up to and including the first index at which the powers stabilise. -/
theorem kernel_truncated_iso (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0) (p : A) (hp : p ∈ M)
    (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2) {n : ℕ} (hn : 0 < n)
    (hstrict : ∀ j : ℕ, 0 < j → j < n → M ^ j ≠ M ^ (j+1)) :
    Nonempty ((A ⧸ (RingHom.ker φ)^n) ≃ₐ[ℂ] (ℂ[X] ⧸ Ideal.span {(X : ℂ[X])^n})) := by
  let I := (RingHom.ker φ)^n
  let f : ℂ[X] →ₐ[ℂ] A ⧸ I := (Ideal.Quotient.mkₐ ℂ I).comp (aeval p)
  have hsurj : Function.Surjective f := by
    intro x
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mkₐ_surjective ℂ I x
    obtain ⟨P, hP⟩ := kernel_polynomial_repr φ M hker p hp hspan a hn
    refine ⟨P, ?_⟩
    exact (Ideal.Quotient.eq.mpr ((mem_kernel_power φ M hker hn _).mp hP)).symm
  have hEq : RingHom.ker f = Ideal.span {(X : ℂ[X])^n} := by
    apply Ideal.ext
    intro P
    rw [RingHom.mem_ker, Ideal.mem_span_singleton]
    change Ideal.Quotient.mk I (aeval p P) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    exact kernel_power_dvd _ p ((hker p).mp hp) n
      (kernel_nonmem φ M hker p hp hspan hstrict) P
  exact ⟨(Ideal.quotientKerAlgEquivOfSurjective hsurj).symm.trans
    (Ideal.quotientEquivAlgOfEq ℂ hEq)⟩

end OpenMultiplication
