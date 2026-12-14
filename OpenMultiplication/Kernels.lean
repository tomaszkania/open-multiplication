module

public import OpenMultiplication.Prelim
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Group.Quotient
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Powers of character kernels

We use powers of the complex submodule underlying the character kernel.
These are algebraic spans of products, including in noncommutative algebras.
-/

open Filter Topology
namespace OpenMultiplication

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]

section Algebra
variable (φ : A →ₐ[ℂ] ℂ) (M : Submodule ℂ A)
    (hker : ∀ x : A, x ∈ M ↔ φ x = 0)

private theorem character_continuous : Continuous φ :=
  (AddMonoidHomClass.lipschitz_of_bound φ 1 fun a => by
    rw [one_mul]
    exact spectrum.norm_le_norm_of_mem (AlgHom.apply_mem_spectrum φ a)).continuous

include hker

private theorem kernel_closed : IsClosed (M : Set A) := by
  have he : (M : Set A) = {x : A | φ x = 0} := Set.ext hker
  rw [he]
  exact isClosed_eq (character_continuous φ) continuous_const

omit [NormOneClass A] [CompleteSpace A] in
private theorem square_le_kernel : M ^ 2 ≤ M := by
  rw [sq, Submodule.mul_le]
  intro x hx y _
  rw [hker, map_mul, (hker _).mp hx, zero_mul]

omit [NormOneClass A] [CompleteSpace A] in
private theorem kernel_sub (x : A) : x - φ x • (1 : A) ∈ M := by
  rw [hker]
  simp

private theorem closed_square_le_kernel : (M ^ 2).topologicalClosure ≤ M :=
  (M ^ 2).topologicalClosure_minimal (square_le_kernel φ M hker)
    (kernel_closed φ M hker)

private noncomputable def diff (φ : A →ₐ[ℂ] ℂ) (J : Submodule ℂ A) (x : A) : A ⧸ J :=
  J.mkQ (x - φ x • (1 : A))

omit hker in
private theorem continuous_diff (J : Submodule ℂ A) : Continuous (diff φ J) :=
  J.continuous_mkQ.comp (continuous_id.sub ((character_continuous φ).smul continuous_const))

omit [NormOneClass A] [CompleteSpace A] in
private theorem diff_product (J : Submodule ℂ A) (hj : M ^ 2 ≤ J) (x y : A) :
    diff φ J (x*y) = φ y • diff φ J x + φ x • diff φ J y := by
  have he : (x - φ x • (1 : A)) * (y - φ y • (1 : A)) ∈ J := by
    apply hj
    rw [sq]
    exact Submodule.mul_mem_mul (kernel_sub φ M hker _) (kernel_sub φ M hker _)
  rw [← sub_eq_zero]
  unfold diff
  rw [← map_smul, ← map_smul, ← map_add, ← map_sub]
  apply (Submodule.Quotient.mk_eq_zero J).mpr
  rw [map_mul, show x * y - (φ x * φ y) • (1 : A) -
      (φ y • (x - φ x • (1 : A)) + φ x • (y - φ y • (1 : A))) =
      (x - φ x • (1 : A)) * (y - φ y • (1 : A)) by
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_sub,
      smul_smul, mul_comm (φ y) (φ x)]
    abel]
  exact he

/-- The first branch of Theorem G. Density of the square implies density
of every positive power in the kernel. -/
theorem closure_powers_of_dense_square (hd : (M ^ 2).topologicalClosure = M)
    (n : ℕ) (hn : 1 ≤ n) : (M ^ n).topologicalClosure = M := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [pow_one]
    exact le_antisymm (M.topologicalClosure_minimal le_rfl (kernel_closed φ M hker))
      M.le_topologicalClosure
  | succ n _ ih =>
    rw [pow_succ]
    apply le_antisymm
    · apply Submodule.topologicalClosure_minimal _ _ (kernel_closed φ M hker)
      rw [Submodule.mul_le]
      intro x _ y hy
      rw [hker, map_mul, (hker _).mp hy, mul_zero]
    · have h : M * M ≤ (M ^ n * M).topologicalClosure := by
        rw [Submodule.mul_le]
        intro x hx y hy
        have hx' : x ∈ closure (↑(M ^ n) : Set A) := by
          rw [← Submodule.topologicalClosure_coe, ih]
          exact hx
        have hc : IsClosed {z : A | z*y ∈ (M ^ n * M).topologicalClosure} :=
          (M ^ n * M).isClosed_topologicalClosure.preimage (continuous_id.mul continuous_const)
        exact closure_minimal (t := {z : A | z*y ∈ (M ^ n * M).topologicalClosure})
          (s := (M ^ n : Submodule ℂ A)) (fun ⦃z⦄ hz =>
          (M ^ n * M).le_topologicalClosure (Submodule.mul_mem_mul hz hy)) hc hx'
      have h' := (M ^ 2).topologicalClosure_minimal
        (show M ^ 2 ≤ (M ^ n * M).topologicalClosure by rwa [sq])
        (M ^ n * M).isClosed_topologicalClosure
      rwa [hd] at h'

private theorem diff_dependent (J : Submodule ℂ A) [IsClosed (J : Set A)]
    (hj : M ^ 2 ≤ J) {p q : A} (hp : p ∈ M) (hq : q ∈ M) (hop : AtPair p q) :
    ¬ LinearIndependent ℂ ![diff φ J p, diff φ J q] := by
  intro hi
  let f : A × A → Fin 2 → (A ⧸ J) := fun z => ![diff φ J z.1, diff φ J z.2]
  have hc : Continuous f := by
    apply continuous_pi
    intro i
    fin_cases i
    · exact (continuous_diff φ J).comp continuous_fst
    · exact (continuous_diff φ J).comp continuous_snd
  have he : ∀ᶠ z in 𝓝 (p,q), LinearIndependent ℂ (f z) :=
    (hc.tendsto (p,q)).eventually hi.eventually
  obtain ⟨ε, he', hpair⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨δ, hd, hfac⟩ := hop ε he'
  obtain ⟨t, ht, htd⟩ := exists_between hd
  obtain ⟨x, y, hx, hy, hxy⟩ := hfac (p*q + (t : ℂ) • (1 : A)) (by
    rw [add_sub_cancel_left, norm_smul, norm_one, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos ht]
    exact htd)
  have heq : φ (x*y) = (t : ℂ) := by
    rw [hxy, map_add, map_mul, (hker _).mp hp, map_smul]
    simp
  have hdxy : diff φ J (x*y) = 0 := by
    unfold diff
    rw [heq, hxy, add_sub_cancel_right]
    apply (Submodule.Quotient.mk_eq_zero J).mpr
    apply hj
    rw [sq]
    exact Submodule.mul_mem_mul hp hq
  have hii : LinearIndependent ℂ ![diff φ J x, diff φ J y] := hpair (y := (x,y)) (by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    exact max_lt hx hy)
  rw [diff_product φ M hker J hj] at hdxy
  obtain ⟨_, hx0⟩ := hii.eq_zero_of_pair hdxy
  rw [map_mul, hx0, zero_mul] at heq
  exact Complex.ofReal_ne_zero.mpr ht.ne' heq.symm

omit [NormOneClass A] [CompleteSpace A] in
private theorem diff_on_kernel (J : Submodule ℂ A) {x : A} (hx : x ∈ M) :
    diff φ J x = J.mkQ x := by
  simp [diff, (hker x).mp hx]

private theorem factor_in_kernel (J : Submodule ℂ A) [IsClosed (J : Set A)]
    (hj : M ^ 2 ≤ J) (hjm : J ≤ M) {p : A} (hp : p ∈ M) (hpj : p ∉ J)
    (hop : AtPair p p) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ z ∈ J, ‖z‖ ≤ 1 →
      ∃ x ∈ M, ∃ y ∈ M, ‖x‖ ≤ K ∧ ‖y‖ ≤ K ∧ p*p + (δ : ℂ) • z = x*y := by
  have hn : diff φ J p ≠ 0 := by
    rw [diff_on_kernel φ M hker J hp]
    exact mt (Submodule.Quotient.mk_eq_zero J).mp hpj
  have he : ∀ᶠ x in 𝓝 p, diff φ J x ≠ 0 :=
    (continuous_diff φ J).continuousAt.eventually_ne hn
  obtain ⟨ε, hε, hdiff⟩ := Metric.eventually_nhds_iff.mp he
  obtain ⟨r, hr, hfac⟩ := hop ε hε
  obtain ⟨δ, hd, hdr⟩ := exists_between hr
  refine ⟨δ, ε + ‖p‖, hd, by positivity, ?_⟩
  intro z hz hzn
  obtain ⟨x, y, hx, hy, hxy⟩ := hfac (p*p+(δ:ℂ) • z) (by
    rw [add_sub_cancel_left, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hd]
    linarith [mul_le_mul_of_nonneg_left hzn hd.le])
  have hx' : diff φ J x ≠ 0 := hdiff (by rwa [dist_eq_norm])
  have hy' : diff φ J y ≠ 0 := hdiff (by rwa [dist_eq_norm])
  have hm : x*y ∈ J := by
    rw [hxy]
    apply J.add_mem _ (J.smul_mem _ hz)
    apply hj
    rw [sq]
    exact Submodule.mul_mem_mul hp hp
  have h0 := (hker _).mp (hjm hm)
  rw [map_mul] at h0
  have h1 : diff φ J (x*y) = 0 := by
    rw [diff_on_kernel φ M hker J (hjm hm)]
    exact (Submodule.Quotient.mk_eq_zero J).mpr hm
  rw [diff_product φ M hker J hj] at h1
  have hh : φ x = 0 ∧ φ y = 0 := by
    rcases mul_eq_zero.mp h0 with h | h
    · rw [h, zero_smul, add_zero] at h1
      exact ⟨h, (smul_eq_zero.mp h1).resolve_right hx'⟩
    · rw [h, zero_smul, zero_add] at h1
      exact ⟨(smul_eq_zero.mp h1).resolve_right hy', h⟩
  exact ⟨x, (hker x).mpr hh.1, y, (hker y).mpr hh.2,
    (norm_le_norm_sub_add x p).trans (by linarith),
    (norm_le_norm_sub_add y p).trans (by linarith), hxy.symm⟩

/-- When the square is not dense it is closed, the first layer has a single
generator, and a fixed neighbourhood in the square has bounded factorisations. -/
theorem kernel_square (hop : OpenMul A) (hne : (M ^ 2).topologicalClosure ≠ M) :
    IsClosed (↑(M ^ 2) : Set A) ∧
    ∃ p ∈ M, p ∉ M ^ 2 ∧ (∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M ^ 2) ∧
    ∃ δ K : ℝ, 0 < δ ∧ 0 < K ∧ ∀ z ∈ M ^ 2, ‖z‖ ≤ 1 →
      ∃ x ∈ M, ∃ y ∈ M, ‖x‖ ≤ K ∧ ‖y‖ ≤ K ∧ p*p + (δ : ℂ) • z = x*y := by
  let J := (M ^ 2).topologicalClosure
  have hj : M ^ 2 ≤ J := (M ^ 2).le_topologicalClosure
  have hjm : J ≤ M := closed_square_le_kernel φ M hker
  have hjc : IsClosed (J : Set A) := (M ^ 2).isClosed_topologicalClosure
  obtain ⟨p,hp,hpj⟩ := IsConcreteLE.not_le_iff_exists.mp (show ¬ M ≤ J from
    fun h => hne (le_antisymm hjm h))
  obtain ⟨δ,K,hd,hK,hfac⟩ := factor_in_kernel φ M hker J hj hjm hp hpj (hop p p)
  have heq : J = M ^ 2 := by
    refine le_antisymm (fun z hz => ?_) hj
    obtain ⟨t,ht,htz⟩ := exists_pos_mul_lt (show (0:ℝ) < 1 by norm_num) ‖z‖
    obtain ⟨x,hx,y,hy,_,_,hxy⟩ := hfac _ (J.smul_mem (t:ℂ) hz) (by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht, mul_comm]
      exact htz.le)
    apply ((M^2).smul_mem_iff (Complex.ofReal_ne_zero.mpr ht.ne')).mp
    apply ((M^2).smul_mem_iff (Complex.ofReal_ne_zero.mpr hd.ne')).mp
    rw [sq, eq_sub_iff_add_eq'.mpr hxy]
    exact (M*M).sub_mem (Submodule.mul_mem_mul hx hy) (Submodule.mul_mem_mul hp hp)
  refine ⟨heq ▸ hjc, p, hp, fun hh => hpj (hj hh), ?_, δ, K, hd, hK,
    fun z hz => hfac z (hj hz)⟩
  intro x hx
  have hn : diff φ J p ≠ 0 := by
    rw [diff_on_kernel φ M hker J hp]
    exact mt (Submodule.Quotient.mk_eq_zero J).mp hpj
  have h := diff_dependent φ M hker J hj hp hx (hop p x)
  rw [LinearIndependent.pair_iff' hn] at h
  push Not at h
  obtain ⟨t, ht⟩ := h
  rw [diff_on_kernel φ M hker J hp, diff_on_kernel φ M hker J hx] at ht
  refine ⟨t, ?_⟩
  rw [← heq]
  apply (Submodule.Quotient.mk_eq_zero J).mp
  change J.mkQ (x - t • p) = 0
  rw [map_sub, map_smul, ht, sub_self]

omit hker [NormOneClass A] [CompleteSpace A] in
/-- A fixed choice of bounds for reducing the complement of the second power
to products of elements of the kernel. -/
theorem kernel_reduction {p : A} (hpn : p ∉ M^2)
    (hclosed : IsClosed (↑(M^2) : Set A)) (hspan : ∀ x ∈ M, ∃ t : ℂ, x - t • p ∈ M^2)
    {δ K : ℝ} (hd : 0 < δ) (hK : 0 < K)
    (hfac : ∀ z ∈ M ^ 2, ‖z‖ ≤ 1 →
      ∃ x ∈ M, ∃ y ∈ M, ‖x‖ ≤ K ∧ ‖y‖ ≤ K ∧ p*p + (δ : ℂ) • z = x*y) :
    ∃ B L : ℝ, 0 < B ∧ 0 < L ∧ ‖p‖ ≤ L ∧ ∀ z ∈ M, ‖z‖ ≤ 1 →
      ∃ (t u : ℂ) (x y : A), x ∈ M ∧ y ∈ M ∧ ‖x‖ ≤ L ∧ ‖y‖ ≤ L ∧
        ‖t‖ ≤ B ∧ ‖u‖ ≤ B ∧ z = t • p + u • (x*y - p*p) := by
  let J := M ^ 2
  have hc : IsClosed (J : Set A) := hclosed
  let P := ‖J.mkQ p‖
  have hP : 0 < P := norm_pos_iff.mpr (mt (Submodule.Quotient.mk_eq_zero J).mp hpn)
  let T := 1 / P
  have hT : 0 < T := by unfold T; positivity
  let R := 1 + T * ‖p‖
  have hR : 0 < R := by unfold R; positivity
  let d : ℂ := (δ:ℂ) * (R:ℂ)⁻¹
  have hdn : d ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd.ne')
    (inv_ne_zero (Complex.ofReal_ne_zero.mpr hR.ne'))
  refine ⟨max T ‖d⁻¹‖, max K ‖p‖, by positivity, by positivity, le_max_right _ _, ?_⟩
  intro z hz hzn
  obtain ⟨t, ht⟩ := hspan z hz
  have ht' : J.mkQ z = t • J.mkQ p := by
    have ht0 : J.mkQ (z - t • p) = 0 := (Submodule.Quotient.mk_eq_zero J).mpr ht
    rwa [map_sub, map_smul, sub_eq_zero] at ht0
  have htn : ‖t‖ ≤ T := by
    apply (le_div_iff₀ hP).mpr
    unfold P
    rw [← norm_smul, ← ht']
    exact (Submodule.Quotient.norm_mk_le J z).trans hzn
  have hr : ‖z - t • p‖ ≤ R := by
    apply (norm_sub_le _ _).trans
    rw [norm_smul]
    exact add_le_add hzn (mul_le_mul_of_nonneg_right htn (norm_nonneg _))
  obtain ⟨x, hx, y, hy, hxK, hyK, hxy⟩ := hfac _ (J.smul_mem (R:ℂ)⁻¹ ht) (by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hR]
    exact (inv_mul_le_iff₀ hR).mpr (by rwa [mul_one]))
  refine ⟨t, d⁻¹, x, y, hx, hy, hxK.trans (le_max_left _ _), hyK.trans (le_max_left _ _),
    htn.trans (le_max_left _ _),
    le_max_right _ _, ?_⟩
  rw [← hxy, add_sub_cancel_left, smul_smul (δ : ℂ), show (δ:ℂ) * (R:ℂ)⁻¹ = d from rfl,
    inv_smul_smul₀ hdn, add_sub_cancel]

end Algebra

end OpenMultiplication
