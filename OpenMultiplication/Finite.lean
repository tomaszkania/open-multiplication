module

public import OpenMultiplication.TheoremG
public import OpenMultiplication.Radical
public import Mathlib.RingTheory.Artinian.Module

@[expose] public section

/-!
# Finite products of truncated polynomial algebras

Under the hypotheses of Lemma 6.1 we first separate the characters by
central idempotents. Nilpotence makes a power of each character kernel
vanish on its own summand. Theorem G then identifies each factor.
-/

open Polynomial
namespace OpenMultiplication
universe u
variable {A : Type u} [NormedRing A] [NormedAlgebra ℂ A]

private theorem finite_characters [FiniteDimensional ℂ (A ⧸ Ring.jacobson A)]
    {q : ℕ} (hq : 0 < q) (hJ : (Ring.jacobson A)^q = 0) : Finite (A →ₐ[ℂ] ℂ) := by
  have kill (φ : A →ₐ[ℂ] ℂ) (a : A) (ha : a ∈ Ring.jacobson A) : φ a = 0 := by
    have haq := Ideal.pow_mem_pow ha q
    rw [hJ, Ideal.zero_eq_bot, Ideal.mem_bot] at haq
    exact (pow_eq_zero_iff hq.ne').mp (by rw [← map_pow, haq, map_zero])
  apply Finite.of_injective (fun φ => Ideal.Quotient.liftₐ _ φ (kill φ))
  intro φ ψ he
  exact AlgHom.ext fun x => DFunLike.congr_fun he (Ideal.Quotient.mk _ x)

private theorem separate (φ : A →ₐ[ℂ] ℂ) (s : Finset (A →ₐ[ℂ] ℂ)) (hs : φ ∉ s) :
    ∃ x : A, φ x = 1 ∧ ∀ ψ ∈ s, ψ x = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, map_one _, by simp⟩
  | @insert ψ s _ ih =>
    rw [Finset.mem_insert, not_or] at hs
    obtain ⟨x, hx, ht⟩ := ih hs.2
    have hne : ∃ a : A, φ a ≠ ψ a := by
      by_contra! h
      exact hs.1 (AlgHom.ext h)
    obtain ⟨a, ha⟩ := hne
    let y := (φ a - ψ a)⁻¹ • (a - algebraMap ℂ A (ψ a))
    have hφ : φ y = 1 := by
      simp [y, inv_mul_cancel₀ (sub_ne_zero.mpr ha)]
    have hψ : ψ y = 0 := by simp [y]
    refine ⟨x*y, by rw [map_mul, hx, hφ, one_mul], ?_⟩
    intro χ hχ
    rw [map_mul]
    rcases Finset.mem_insert.mp hχ with rfl|h
    · rw [hψ, mul_zero]
    · rw [ht χ h, zero_mul]

variable [NormOneClass A] [CompleteSpace A]

private theorem vanish_mem_rad (hop : OpenMul A) (x : A) (hx : ∀ φ : A →ₐ[ℂ] ℂ, φ x = 0) :
    x ∈ Ring.jacobson A := by
  apply Submodule.mem_sInf.mpr
  intro L hL
  have hm : Ideal.IsMaximal L := Ideal.isMaximal_def.mpr hL
  have ht := maximal_two_sided hop L
  have : Nontrivial (A ⧸ L) := Submodule.Quotient.nontrivial_iff.mpr hm.ne_top
  have hs : Function.Surjective (Algebra.ofId ℂ (A ⧸ L)) := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨z, hz⟩ := acts_by_scalars hop L a
    exact ⟨z, Ideal.Quotient.eq.mpr hz⟩
  let e := AlgEquiv.ofBijective (Algebra.ofId ℂ (A ⧸ L)) ⟨(algebraMap ℂ (A ⧸ L)).injective, hs⟩
  have he : e.symm (Ideal.Quotient.mk L x) = 0 := hx (e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ ℂ L))
  rw [e.symm_apply_eq, map_zero, Ideal.Quotient.eq_zero_iff_mem] at he
  exact he

private theorem unit_of_eval_one (hop : OpenMul A) (hnil : IsNilpotent (Ring.jacobson A))
    (x : A) (hx : ∀ φ : A →ₐ[ℂ] ℂ, φ x = 1) : IsUnit x := by
  obtain ⟨q,hq⟩ := hnil
  have hm := vanish_mem_rad hop (1-x) (fun φ => by rw [map_sub, map_one, hx, sub_self])
  have he := Ideal.pow_mem_pow hm q
  rw [hq, Ideal.zero_eq_bot, Ideal.mem_bot] at he
  simpa only [sub_sub_cancel] using IsNilpotent.isUnit_one_sub (show IsNilpotent (1-x) from ⟨q,he⟩)

private theorem separate_idempotent [Fintype (A →ₐ[ℂ] ℂ)] (hop : OpenMul A)
    {q : ℕ} (hq : 0 < q) (hJ : (Ring.jacobson A)^q = 0) (φ : A →ₐ[ℂ] ℂ) :
    ∃ e : A, IsIdempotentElem e ∧ φ e = 1 ∧ ∀ ψ : A →ₐ[ℂ] ℂ, ψ ≠ φ → ψ e = 0 := by
  classical
  obtain ⟨p,hp,hp'⟩ := separate φ (Finset.univ.erase φ) (Finset.notMem_erase _ _)
  have he (ψ : A →ₐ[ℂ] ℂ) (h : ψ ≠ φ) : ψ p = 0 :=
    hp' ψ (Finset.mem_erase.mpr ⟨h,Finset.mem_univ _⟩)
  let x := p^q
  let y := (1-p)^q
  have hx : φ x = 1 := by simp [x, hp]
  have hx' (ψ : A →ₐ[ℂ] ℂ) (h : ψ ≠ φ) : ψ x = 0 := by simp [x, he ψ h, hq.ne']
  have hxys (ψ : A →ₐ[ℂ] ℂ) : ψ (x+y) = 1 := by
    by_cases h : ψ = φ
    · subst ψ
      simp [hx, y, hp, hq.ne']
    · simp [hx' ψ h, y, he ψ h]
  have hxy : x*y = 0 := by
    have hm : p*(1-p) ∈ Ring.jacobson A := by
      apply vanish_mem_rad hop
      intro ψ
      by_cases h : ψ = φ
      · subst ψ; simp [hp]
      · simp [he ψ h]
    have h := Ideal.pow_mem_pow hm q
    rw [hJ, Ideal.zero_eq_bot, Ideal.mem_bot,
      ((Commute.one_right p).sub_right (Commute.refl p)).mul_pow] at h
    exact h
  obtain ⟨u,hu⟩ := (unit_of_eval_one hop ⟨q,hJ⟩ (x+y) hxys).exists_right_inv
  have heu : x*u + y*u = 1 := by rwa [← add_mul]
  have hr := reversible_of_zero_open (A := A) (fun a b _ => hop a b)
  refine ⟨x*u, ?_, ?_, fun ψ h => by rw [map_mul, hx' ψ h, zero_mul]⟩
  · have hh : x*u * (y*u) = 0 := by rw [← mul_assoc, hr.sandwich hxy, zero_mul]
    rw [show y*u = 1-x*u by rw [← heu, add_sub_cancel_left],
      mul_sub, mul_one, sub_eq_zero] at hh
    exact hh.symm
  · have hh := congrArg φ hu
    rw [map_mul, hxys, map_one] at hh
    rw [map_mul, hx]
    exact hh

private theorem peak_kills (hop : OpenMul A)
    {q : ℕ} (hq : 0 < q) (hJ : (Ring.jacobson A)^q = 0) (φ : A →ₐ[ℂ] ℂ)
    {e : A} (he : IsIdempotentElem e) (hψ : ∀ ψ : A →ₐ[ℂ] ℂ, ψ ≠ φ → ψ e = 0) :
    ∀ x ∈ (RingHom.ker φ)^q, x * e = 0 := by
  have hc := (reversible_of_zero_open (A := A)
    (fun a b _ => hop a b)).central_idempotent he
  let M := LinearMap.ker φ.toLinearMap
  have hm : ∀ x : A, x ∈ M ↔ φ x = 0 := fun _ => Iff.rfl
  have h (n : ℕ) (hn : 0 < n) (x : A) (hx : x ∈ M^n) : x*e ∈ (Ring.jacobson A)^n := by
    induction n, hn using Nat.le_induction generalizing x with
    | base =>
      rw [Submodule.pow_one] at hx ⊢
      apply vanish_mem_rad hop
      intro ψ
      rw [map_mul]
      by_cases h : ψ = φ
      · subst ψ
        rw [(hm x).mp hx, zero_mul]
      · rw [hψ ψ h, mul_zero]
    | succ n _ ih =>
      rw [Submodule.pow_succ] at hx ⊢
      refine Submodule.mul_induction_on (C := fun z =>
        z*e ∈ (Ring.jacobson A)^n * Ring.jacobson A) hx ?_ ?_
      · intro a ha b hb
        have hbe : b * e ∈ Ring.jacobson A := by
          apply vanish_mem_rad hop
          intro ψ
          rw [map_mul]
          by_cases h : ψ = φ
          · subst ψ
            rw [(hm b).mp hb, zero_mul]
          · rw [hψ ψ h, mul_zero]
        have hprod := Ideal.mul_mem_mul (ih a ha) hbe
        rwa [mul_assoc, ← mul_assoc e, hc b, mul_assoc b, he.eq, ← mul_assoc] at hprod
      · intro a b ha hb
        rw [add_mul]
        exact Submodule.add_mem _ ha hb
  intro x hx
  have ht := h q hq x ((mem_kernel_power φ M hm hq x).mpr hx)
  rwa [hJ, Ideal.zero_eq_bot, Ideal.mem_bot] at ht

private theorem local_factor (hop : OpenMul A) (φ : A →ₐ[ℂ] ℂ)
    {e : A} (hφ : φ e = 1) {q : ℕ} (hq : 0 < q)
    (hkill : ∀ x ∈ (RingHom.ker φ)^q, x * e = 0) :
    ∃ n : ℕ, 0 < n ∧ (∀ x ∈ (RingHom.ker φ)^n, x * e = 0) ∧
      Nonempty ((A ⧸ (RingHom.ker φ)^n) ≃ₐ[ℂ] (ℂ[X] ⧸ Ideal.span {(X : ℂ[X])^n})) := by
  rcases (theoremG hop φ).1 with hd | ⟨n,hn,_,hstab,hi⟩
  · let M := LinearMap.ker φ.toLinearMap
    have hm : ∀ x : A, x ∈ M ↔ φ x = 0 := fun _ => Iff.rfl
    have hd' : (M^2).topologicalClosure = M := by
      apply SetLike.ext'
      rw [Submodule.topologicalClosure_coe,
        show (↑(M^2) : Set A) = ↑((RingHom.ker φ)^2) from
          Set.ext (mem_kernel_power φ M hm (by decide)), hd]
      rfl
    have hk : ∀ x ∈ M, x * e = 0 := by
      have hh : (↑(M^q) : Set A) ⊆ {x | x * e = 0} :=
        fun x hx => hkill x ((mem_kernel_power φ M hm hq x).mp hx)
      have ht := closure_minimal hh (isClosed_eq (continuous_mul_const e) continuous_const)
      rw [← Submodule.topologicalClosure_coe, closure_powers_of_dense_square φ M hm hd' q hq] at ht
      exact fun _ hx => ht hx
    refine ⟨1, Nat.one_pos, ?_, ?_⟩
    · rw [Submodule.pow_one]
      exact hk
    · apply kernel_truncated_iso φ M hm 0 (M.zero_mem) _ Nat.one_pos (by intros; omega)
      intro x hx
      refine ⟨0, ?_⟩
      have hs : 1-e ∈ M := (hm _).mpr (by rw [map_sub, map_one, hφ, sub_self])
      have h := Submodule.mul_mem_mul hx hs
      rwa [zero_smul, sub_zero, pow_two, ← show x * (1-e) = x by
        rw [mul_sub, mul_one, hk x hx, sub_zero]]
  · refine ⟨n, by omega, ?_, hi⟩
    have hh : ∀ k : ℕ, n ≤ k → (RingHom.ker φ)^k = (RingHom.ker φ)^n := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => rfl
      | succ k _ ih =>
        rw [Submodule.pow_succ, ih, ← Submodule.pow_succ]
        exact hstab.symm
    intro x hx
    apply hkill
    apply Ideal.pow_le_pow_right (le_max_right n q)
    rwa [hh _ (le_max_left n q)]

private theorem assemble [Fintype (A →ₐ[ℂ] ℂ)] (hop : OpenMul A)
    (hnil : IsNilpotent (Ring.jacobson A))
    (e : (A →ₐ[ℂ] ℂ) → A) (he : ∀ φ, IsIdempotentElem (e φ))
    (hself : ∀ φ : A →ₐ[ℂ] ℂ, φ (e φ) = 1)
    (hother : ∀ φ ψ : A →ₐ[ℂ] ℂ, ψ ≠ φ → ψ (e φ) = 0)
    (n : (A →ₐ[ℂ] ℂ) → ℕ) (hn : ∀ φ, 0 < n φ)
    (hkill : ∀ φ, ∀ x ∈ (RingHom.ker φ)^(n φ), x * e φ = 0) :
    Nonempty (A ≃ₐ[ℂ] ((φ : A →ₐ[ℂ] ℂ) → A ⧸ (RingHom.ker φ)^(n φ))) := by
  classical
  let I (φ : A →ₐ[ℂ] ℂ) := (RingHom.ker φ)^(n φ)
  let π (φ : A →ₐ[ℂ] ℂ) := Ideal.Quotient.mkₐ ℂ (I φ)
  let F := AlgHom.pi π
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have hu : IsUnit (∑ φ, e φ) := by
      apply unit_of_eval_one hop hnil
      intro ψ
      rw [map_sum, Finset.sum_eq_single_of_mem ψ (Finset.mem_univ _)]
      · exact hself ψ
      · intro φ _ h
        exact hother φ ψ (Ne.symm h)
    apply hu.mul_right_cancel
    rw [zero_mul, Finset.mul_sum]
    exact Finset.sum_eq_zero fun φ _ => hkill φ x
      (Ideal.Quotient.eq_zero_iff_mem.mp (congrFun hx φ))
  have hs : Function.Surjective F := by
    intro y
    choose z hz using fun φ => Ideal.Quotient.mkₐ_surjective ℂ (I φ) (y φ)
    refine ⟨∑ φ, z φ * e φ, ?_⟩
    funext ψ
    change π ψ _ = _
    rw [map_sum, Finset.sum_eq_single_of_mem ψ (Finset.mem_univ _)]
    · have hp : π ψ (e ψ) = 1 := by
        rw [← map_one (π ψ)]
        apply Ideal.Quotient.eq.mpr
        have h : 1 - e ψ ∈ RingHom.ker ψ := by
          rw [RingHom.mem_ker, map_sub, map_one, hself, sub_self]
        have ht := Ideal.pow_mem_pow h (n ψ)
        rw [(he ψ).one_sub.pow_eq (hn ψ).ne'] at ht
        simpa only [neg_sub] using (I ψ).neg_mem ht
      rw [map_mul, hp, mul_one]
      exact hz ψ
    · intro φ _ h
      have hp : π ψ (e φ) = 0 := by
        apply Ideal.Quotient.eq_zero_iff_mem.mpr
        have ht := Ideal.pow_mem_pow (RingHom.mem_ker.mpr (hother φ ψ (Ne.symm h))) (n ψ)
        rwa [(he φ).pow_eq (hn ψ).ne'] at ht
      rw [map_mul, hp, mul_zero]
  exact ⟨AlgEquiv.ofBijective F ⟨hi,hs⟩⟩

/-- Lemma 6.1, the product decomposition. Nilpotence suffices even when
finite dimensionality is initially known only for the semisimple quotient. -/
theorem finite_decomposition [FiniteDimensional ℂ (A ⧸ Ring.jacobson A)]
    (hop : OpenMul A) (hnil : IsNilpotent (Ring.jacobson A)) :
    ∃ (ι : Type u) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 0 < n i) ∧
      Nonempty (A ≃ₐ[ℂ] ((i : ι) → ℂ[X] ⧸ Ideal.span {(X : ℂ[X])^(n i)})) := by
  classical
  obtain ⟨r, hr⟩ := hnil
  have hJ : (Ring.jacobson A)^(r+1) = 0 := by rw [Submodule.pow_succ, hr, zero_mul]
  let _ := finite_characters (Nat.succ_pos r) hJ
  let _ := Fintype.ofFinite (A →ₐ[ℂ] ℂ)
  choose e he hself hother using separate_idempotent hop (Nat.succ_pos r) hJ
  have hk := fun φ => peak_kills hop (Nat.succ_pos r) hJ φ (he φ) (hother φ)
  choose n hn hkill hi using fun φ => local_factor hop φ (hself φ) (Nat.succ_pos r) (hk φ)
  obtain ⟨F⟩ := assemble hop ⟨r, hr⟩ e he hself hother n hn hkill
  exact ⟨_, inferInstance, n, hn, ⟨F.trans (AlgEquiv.piCongrRight (fun i => (hi i).some))⟩⟩

/-- The necessity assertion in Corollary 6.2. -/
theorem finite_dimensional_decomposition [FiniteDimensional ℂ A] (hop : OpenMul A) :
    ∃ (ι : Type u) (_ : Fintype ι) (n : ι → ℕ), (∀ i, 0 < n i) ∧
      Nonempty (A ≃ₐ[ℂ] ((i : ι) → ℂ[X] ⧸ Ideal.span {(X : ℂ[X])^(n i)})) := by
  let _ := IsArtinianRing.of_finite ℂ A
  exact finite_decomposition hop IsSemiprimaryRing.isNilpotent

end OpenMultiplication
