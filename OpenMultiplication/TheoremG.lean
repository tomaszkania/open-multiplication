module

public import OpenMultiplication.JetGrowth
public import OpenMultiplication.Stabilisation

@[expose] public section

/-!
# Theorem G

The powers appearing in the final statement are powers of the two-sided
ideal given by the kernel of an algebra character. The coefficient argument
is carried out with the corresponding complex submodule.
-/

open Polynomial
namespace OpenMultiplication

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]

private theorem powers_constant (M : Submodule ℂ A) {N : ℕ}
    (hN : M ^ N = M ^ (N+1)) (n : ℕ) (hn : N ≤ n) : M ^ n = M ^ N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n _ ih =>
    rw [pow_succ, ih, ← pow_succ]
    exact hN.symm

variable [NormOneClass A] [CompleteSpace A]

private theorem kernel_non_dense_case (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0)
    (hop : OpenMul A) (hne : (M^2).topologicalClosure ≠ M) :
    (∃ N : ℕ, 2 ≤ N ∧ (∀ n : ℕ, 0 < n → IsClosed (↑(M^n) : Set A)) ∧
       M^N = M^(N+1) ∧
       Nonempty ((A ⧸ (RingHom.ker φ)^N) ≃ₐ[ℂ] (ℂ[X] ⧸ Ideal.span {(X : ℂ[X])^N}))) ∧
    (∀ a b : A, ∀ n : ℕ, 0 < n → a*b-b*a ∈ M^n) := by
  obtain ⟨hc,p,hp,hpn,hspan,δ,K,hd,hK,hfac⟩ := kernel_square φ M hker hop hne
  refine ⟨?_, fun a b n hn => kernel_commutator_pow φ M hker p hp hspan a b hn⟩
  obtain ⟨B,L,hB,hL,hpL,hred⟩ := kernel_reduction M hpn hc hspan hd hK hfac
  obtain ⟨r,C,hr,hC,hbound⟩ := kernel_jet_growth φ M hker p hp B L hB hL hpL hred
  have hex : ∃ j : ℕ, 0 < j ∧ M^j = M^(j+1) := by
    by_contra! hstrict
    obtain ⟨D,h0,hdp,h1,hmul,_⟩ := kernel_coefficients_all φ M hker p hp hspan hstrict
    exact no_infinite_jets p D hdp h1 hmul r C hr hC
      (fun n => hbound D n h0 (fun j _ => hdp j) (fun j _ => h1 j) (fun j _ => hmul j)) hop
  classical
  let N := Nat.find hex
  have hN : 0 < N ∧ M^N = M^(N+1) := Nat.find_spec hex
  have hN2 : 2 ≤ N := by
    by_contra! h
    have hn1 : N = 1 := by omega
    have he := hN.2
    rw [hn1, pow_one] at he
    exact hpn (he ▸ hp)
  have hstrict : ∀ j : ℕ, 0 < j → j < N → M^j ≠ M^(j+1) := by
    intro j hj hjN heq
    exact (Nat.find_min hex hjN) ⟨hj, heq⟩
  refine ⟨N,hN2,?_,hN.2,kernel_truncated_iso φ M hker p hp hspan hN.1 hstrict⟩
  have closed (n : ℕ) (hn : 0 < n) (hnN : n ≤ N) : IsClosed (↑(M^n) : Set A) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    obtain ⟨D,h0,hdp,h1,hmul,hzero⟩ := kernel_coefficients φ M hker p hp hspan j
      (fun i hi hij => hstrict i hi (by omega))
    exact closed_of_jet_bound _ D j r C hr (hbound D j h0 hdp h1 hmul) (hzero j le_rfl)
  intro n hn
  rcases le_total n N with h | h
  · exact closed n hn h
  · rw [powers_constant M hN.2 n h]
    exact closed N hN.1 le_rfl

/-- **Theorem G.** Either the square is dense in the character kernel,
or all its powers are closed and they stabilise at a truncated polynomial
quotient. Every commutator belongs to the closure of every positive power. -/
theorem theoremG (hop : OpenMul A) (φ : A →ₐ[ℂ] ℂ) :
    (closure (↑((RingHom.ker φ)^2) : Set A) = ↑(RingHom.ker φ) ∨
      ∃ N : ℕ, 2 ≤ N ∧ (∀ n : ℕ, IsClosed (↑((RingHom.ker φ)^n) : Set A)) ∧
        (RingHom.ker φ)^N = (RingHom.ker φ)^(N+1) ∧
        Nonempty ((A ⧸ (RingHom.ker φ)^N) ≃ₐ[ℂ] (ℂ[X] ⧸ Ideal.span {(X : ℂ[X])^N}))) ∧
    ∀ a b : A, ∀ n : ℕ, 0 < n → a*b-b*a ∈ closure (↑((RingHom.ker φ)^n) : Set A) := by
  let M := LinearMap.ker φ.toLinearMap
  have hker : ∀ x : A, x ∈ M ↔ φ x = 0 := fun _ => Iff.rfl
  have eqpow (n : ℕ) (hn : 0 < n) :
      (↑((RingHom.ker φ)^n) : Set A) = (↑(M^n) : Set A) :=
    Set.ext fun x => (mem_kernel_power φ M hker hn x).symm
  by_cases hd : (M^2).topologicalClosure = M
  · have eq (n : ℕ) (hn : 0 < n) :
        closure (↑((RingHom.ker φ)^n) : Set A) = ↑M := by
      rw [eqpow n hn, ← Submodule.topologicalClosure_coe,
        closure_powers_of_dense_square φ M hker hd n hn]
    refine ⟨Or.inl (eq 2 (by decide)), fun a b n hn => ?_⟩
    rw [eq n hn]
    change a*b-b*a ∈ M
    rw [hker, map_sub, map_mul, map_mul, mul_comm, sub_self]
  obtain ⟨⟨N,hN,hc,hstab,hiso⟩,hcomm⟩ := kernel_non_dense_case φ M hker hop hd
  refine ⟨Or.inr ⟨N,hN,?_,?_,hiso⟩, ?_⟩
  · rintro (_|n)
    · rw [Submodule.pow_zero, Ideal.one_eq_top]
      exact isClosed_univ
    · rw [eqpow _ (Nat.succ_pos n)]
      exact hc _ (Nat.succ_pos n)
  · apply SetLike.coe_injective
    rw [eqpow N (by omega), eqpow (N+1) (by omega), hstab]
  · intro a b n hn
    rw [eqpow n hn]
    exact subset_closure (hcomm a b n hn)

end OpenMultiplication
