module

public import OpenMultiplication.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Polynomial.CauchyBound
public import Mathlib.RingTheory.AdjoinRoot

@[expose] public section

/-!
# Open multiplication for finite-dimensional algebras with one generator

The sufficiency argument of Corollary 6.2 works for any polynomial relation
on the generator. We use a linear section of polynomial evaluation and lift
a pair to monic polynomials. Cauchy's bound yields a convergent subsequence
of the ordered roots of a perturbed product. We then divide up the limiting
roots with their multiplicities and use the same indices along the subsequence.
-/

open Polynomial Filter Topology
open scoped NNReal

namespace OpenMultiplication

private theorem select_roots {n : ℕ} (z : Fin n → ℂ)
    {s : Multiset (Fin n)} {p q : Multiset ℂ} (h : s.map z = p + q) :
    ∃ t ≤ s, t.map z = p := by
  induction p using Multiset.induction_on generalizing s with
  | empty => exact ⟨0, Multiset.zero_le _, Multiset.map_zero _⟩
  | cons a p ih =>
    rw [Multiset.cons_add] at h
    obtain ⟨i, hi, rfl, he⟩ := (Multiset.map_eq_cons _ _ _ _).mpr h
    obtain ⟨t, ht, ht'⟩ := ih he
    exact ⟨i ::ₘ t, (Multiset.cons_le_cons i ht).trans (Multiset.cons_erase hi).le,
      by rw [Multiset.map_cons, ht']⟩

private theorem root_listing (p : ℂ[X]) {n : ℕ} (hn : p.natDegree = n) :
    ∃ z : Fin n → ℂ, Finset.univ.val.map z = p.roots := by
  have he : n = p.roots.toList.length := by
    rw [Multiset.length_toList, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, hn]
  rw [he]
  exact ⟨p.roots.toList.get, by rw [Fin.univ_val_map, List.ofFn_get, Multiset.coe_toList]⟩

private noncomputable def poly_part {n : ℕ} (s : Finset (Fin n)) (z : Fin n → ℂ) : ℂ[X] :=
  ∏ i ∈ s, (X - C (z i))

private theorem poly_part_eq {n : ℕ} (s : Finset (Fin n)) (z : Fin n → ℂ) :
    poly_part s z = ((s.val.map z).map (fun a => X - C a)).prod := by
  rw [poly_part, Finset.prod_eq_multiset_prod, Multiset.map_map]
  rfl

private theorem poly_part_mul {n : ℕ} (s : Finset (Fin n)) (z : Fin n → ℂ) :
    poly_part s z * poly_part sᶜ z = poly_part Finset.univ z :=
  Finset.prod_mul_prod_compl s _

private theorem split_listing {n : ℕ} {p q : ℂ[X]} (hp : p.Monic) (hq : q.Monic)
    (z : Fin n → ℂ) (hz : poly_part Finset.univ z = p * q) :
    ∃ s : Finset (Fin n), poly_part s z = p ∧ poly_part sᶜ z = q := by
  have h := congrArg Polynomial.roots hz
  rw [poly_part_eq, roots_multiset_prod_X_sub_C, roots_mul (hp.mul hq).ne_zero] at h
  obtain ⟨t, ht, htp⟩ := select_roots z h
  let s : Finset (Fin n) := ⟨t, Multiset.nodup_of_le ht Finset.univ.nodup⟩
  have hs : poly_part s z = p := by
    rw [poly_part_eq, show s.val.map z = p.roots from htp]
    exact ((IsAlgClosed.splits p).eq_prod_roots_of_monic hp).symm
  refine ⟨s, hs, mul_left_cancel₀ hp.ne_zero ?_⟩
  exact (congrArg (· * poly_part sᶜ z) hs.symm).trans ((poly_part_mul s z).trans hz)

private theorem root_subsequence {n : ℕ} (p : ℕ → ℂ[X]) (P : ℂ[X])
    (hm : ∀ k, (p k).Monic) (hd : ∀ k, (p k).natDegree = n)
    (hc : ∀ i, Tendsto (fun k => (p k).coeff i) atTop (𝓝 (P.coeff i)))
    (he : ∀ x, Tendsto (fun k => (p k).eval x) atTop (𝓝 (P.eval x))) :
    ∃ (z : ℕ → Fin n → ℂ) (u : Fin n → ℂ) (φ : ℕ → ℕ),
      StrictMono φ ∧ (∀ k, poly_part Finset.univ (z k) = p k) ∧
      Tendsto (z ∘ φ) atTop (𝓝 u) ∧ poly_part Finset.univ u = P := by
  choose z hz using fun k => root_listing (p k) (hd k)
  have hz' (k : ℕ) : poly_part Finset.univ (z k) = p k := by
    rw [poly_part_eq, hz]
    exact ((IsAlgClosed.splits _).eq_prod_roots_of_monic (hm k)).symm
  let M := (Finset.range n).sup (fun i => ‖P.coeff i‖₊) + 1
  have hb : ∀ᶠ k in atTop, ∀ i ∈ Finset.range n, ‖(p k).coeff i‖₊ < M := by
    apply (eventually_all_finite (Finset.range n).finite_toSet).mpr
    intro i hi
    exact (hc i).nnNorm.eventually_lt_const
      ((Finset.le_sup (f := fun i => ‖P.coeff i‖₊) hi).trans_lt (lt_add_one _))
  have hzB : ∀ᶠ k in atTop, z k ∈ Metric.closedBall 0 (↑(M + 1 : ℝ≥0) : ℝ) := by
    filter_upwards [hb] with k hk
    have hbound : (p k).cauchyBound ≤ M + 1 := by
      rw [cauchyBound, hd, (hm k).leadingCoeff, nnNorm_one, div_one]
      exact add_le_add_left (Finset.sup_le fun i hi => (hk i hi).le) _
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    have hi : z k i ∈ (p k).roots := by
      rw [← hz]
      exact Multiset.mem_map.mpr ⟨i, by simp, rfl⟩
    change (↑‖z k i‖₊ : ℝ) ≤ ↑(M + 1 : ℝ≥0)
    apply NNReal.coe_le_coe.mpr
    exact (((mem_roots (hm k).ne_zero).mp hi).norm_lt_cauchyBound
      (hm k).ne_zero).le.trans hbound
  obtain ⟨u, -, φ, hφ, hu⟩ := (isCompact_closedBall _ _).tendsto_subseq' hzB.frequently
  refine ⟨z, u, φ, hφ, hz', hu, Polynomial.funext fun x => ?_⟩
  have hcont : Continuous fun y : Fin n → ℂ => (poly_part Finset.univ y).eval x := by
    simp only [poly_part, eval_prod, eval_sub, eval_X, eval_C]
    exact continuous_finsetProd _ fun i _ => continuous_const.sub (continuous_apply i)
  apply tendsto_nhds_unique (hcont.continuousAt.tendsto.comp hu)
  simpa only [Function.comp_def, hz'] using (he x).comp hφ.tendsto_atTop

variable {A : Type*} [NormedCommRing A] [NormedAlgebra ℂ A]

private theorem continuous_part {n : ℕ} (t : A) (s : Finset (Fin n)) :
    Continuous fun z : Fin n → ℂ => aeval t (poly_part s z) := by
  simp only [poly_part, map_prod, map_sub, aeval_X, aeval_C]
  exact continuous_finsetProd _ fun i _ =>
    continuous_const.sub ((continuous_algebraMap ℂ A).comp (continuous_apply i))

variable [FiniteDimensional ℂ A]

private theorem monic_section (t : A) (ht : Function.Surjective (aeval (R := ℂ) t)) :
    ∃ (L : A →ₗ[ℂ] ℂ[X]) (P : ℂ[X]), P.Monic ∧ aeval t P = 0 ∧
      (∀ a, aeval t (L a) = a) ∧ (∀ a, (L a).natDegree < P.natDegree) := by
  obtain ⟨L, hL⟩ := (aeval (R := ℂ) t).toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr ht)
  let b := Module.finBasis ℂ A
  let d := Finset.univ.sup (fun i => (L (b i)).natDegree)
  have hdeg (a : A) : (L a).natDegree ≤ d := by
    rw [← b.sum_repr a, map_sum]
    apply natDegree_sum_le_of_forall_le
    intro i hi
    rw [map_smul]
    exact (natDegree_smul_le _ _).trans (Finset.le_sup (f := fun i => (L (b i)).natDegree) hi)
  obtain ⟨Q, hQ, hQt⟩ := Algebra.IsIntegral.isIntegral (R := ℂ) t
  change aeval t Q = 0 at hQt
  refine ⟨L, X ^ (d + 1) * Q, (monic_X_pow _).mul hQ, by rw [map_mul, hQt, mul_zero],
    fun a => DFunLike.congr_fun hL a, fun a => ?_⟩
  rw [natDegree_mul (monic_X_pow _).ne_zero hQ.ne_zero, natDegree_X_pow]
  exact lt_of_le_of_lt (hdeg a) (lt_of_lt_of_le (Nat.lt_succ_self d) (Nat.le_add_right _ _))

/-- The sufficient direction of Corollary 6.2 in the equivalent form of
a finite-dimensional algebra generated by a single element. -/
theorem openMul_of_generator (t : A) (ht : Function.Surjective (aeval (R := ℂ) t)) :
    OpenMul A := by
  obtain ⟨L, T, hT, hTt, hL, hdeg⟩ := monic_section t ht
  intro a b ε hε
  let P := T + L a
  let Q := T + L b
  have hp : P.Monic := hT.add_of_left (degree_lt_degree (hdeg a))
  have hq : Q.Monic := hT.add_of_left (degree_lt_degree (hdeg b))
  have hpa : aeval t P = a := by simp only [P, map_add, hTt, hL, zero_add]
  have hqb : aeval t Q = b := by simp only [Q, map_add, hTt, hL, zero_add]
  -- A failure of openness supplies arbitrarily small perturbations without nearby factors.
  by_contra! h
  obtain ⟨r, -, hr, hr'⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  choose c hc hbad using fun k => h (r k) (hr k)
  have hc' : Tendsto (fun k => c k - a * b) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro δ hδ
    filter_upwards [hr'.eventually_lt_const hδ] with k hk
    simpa only [dist_zero_right] using (hc k).trans hk
  let F (k : ℕ) := P * Q + L (c k - a * b)
  have hlt (k : ℕ) : (L (c k - a * b)).natDegree < (P * Q).natDegree := by
    rw [natDegree_mul hp.ne_zero hq.ne_zero,
      show P.natDegree = T.natDegree from natDegree_add_eq_left_of_natDegree_lt (hdeg a)]
    exact (hdeg _).trans_le (Nat.le_add_right _ _)
  have hm (k : ℕ) : (F k).Monic := (hp.mul hq).add_of_left (degree_lt_degree (hlt k))
  have hd (k : ℕ) : (F k).natDegree = (P * Q).natDegree :=
    natDegree_add_eq_left_of_natDegree_lt (hlt k)
  -- In particular, both the coefficients and the values at each complex number converge.
  have hlim (f : ℂ[X] →ₗ[ℂ] ℂ) :
      Tendsto (fun k => f (F k)) atTop (𝓝 (f (P * Q))) := by
    have hl := (f.comp L).continuous_of_finiteDimensional.continuousAt.tendsto.comp hc'
    simpa only [F, map_add, Function.comp_def, LinearMap.comp_apply, map_zero, add_zero]
      using hl.const_add (f (P * Q))
  obtain ⟨z, u, φ, -, hz, hu, he⟩ := root_subsequence F (P * Q) hm hd
    (fun i => hlim (lcoeff ℂ i)) (fun x => hlim (leval x))
  -- Choose the indices only after taking the limit, allowing shared roots of P and Q.
  obtain ⟨s, hs, hs'⟩ := split_listing hp hq u he
  have hclose (S) : ∀ᶠ k in atTop,
      ‖aeval t (poly_part S (z (φ k))) - aeval t (poly_part S u)‖ < ε := by
    simpa only [dist_eq_norm, Function.comp_def] using Metric.tendsto_nhds.mp
      ((continuous_part t S).continuousAt.tendsto.comp hu) ε hε
  obtain ⟨k, hk, hk'⟩ := ((hclose s).and (hclose sᶜ)).exists
  rw [hs, hpa] at hk
  rw [hs', hqb] at hk'
  apply hbad (φ k)
  refine ⟨_, _, hk, hk', ?_⟩
  rw [← map_mul, poly_part_mul, hz]
  simp only [F, map_add, map_mul, hpa, hqb, hL, add_sub_cancel]

/-- For distinct translates of the coordinate, the Chinese remainder theorem
gives a generator of a product of truncated polynomial algebras. -/
theorem truncatedProduct_generator {ι : Type*} [Finite ι] (n : ι → ℕ) :
    ∃ t : ∀ i, AdjoinRoot ((X : ℂ[X]) ^ n i),
      Function.Surjective (aeval (R := ℂ) t) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let c : ι ↪ ℂ := (Fintype.equivFin ι).toEmbedding.trans
    (Fin.valEmbedding.trans (Infinite.natEmbedding ℂ))
  let B i := AdjoinRoot ((X : ℂ[X]) ^ n i)
  let t (i : ι) : B i := AdjoinRoot.root ((X : ℂ[X]) ^ n i) + algebraMap ℂ (B i) (c i)
  let Y (i : ι) : ℂ[X] := X - C (c i)
  have ht (i : ι) : aeval (t i) (Y i) = AdjoinRoot.root ((X : ℂ[X]) ^ n i) := by
    simp only [Y, map_sub, aeval_X, aeval_C, t, add_sub_cancel_right]
  let I i := Ideal.span ({Y i ^ n i} : Set ℂ[X])
  have hI : Pairwise (Function.onFun IsCoprime I) := by
    intro i j hij
    apply (Ideal.isCoprime_span_singleton_iff _ _).mpr
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr (c.injective.ne hij)).isUnit).pow
  refine ⟨t, fun x => ?_⟩
  choose p hp using fun i => AdjoinRoot.mk_surjective (x i)
  obtain ⟨q, hq⟩ := Ideal.pi_quotient_surjective hI
    (fun i => Ideal.Quotient.mk (I i) ((p i).comp (Y i)))
  refine ⟨q, ?_⟩
  funext i
  change Pi.evalAlgHom ℂ B i (aeval t q) = x i
  rw [← aeval_algHom_apply]
  change aeval (t i) q = x i
  have hd : Y i ^ n i ∣ q - (p i).comp (Y i) :=
    Ideal.mem_span_singleton.mp (Ideal.Quotient.eq.mp (hq i))
  have hz : aeval (t i) (Y i ^ n i) = 0 := by
    rw [map_pow, ht, ← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]
  obtain ⟨r, hr⟩ := hd
  have h := congrArg (aeval (t i)) hr
  rw [map_sub, map_mul, hz, zero_mul, aeval_comp, ht, AdjoinRoot.aeval_eq, hp] at h
  exact sub_eq_zero.mp h

/-- Corollary 6.2, sufficiency. Here `AdjoinRoot (X ^ n)` is the quotient
of the complex polynomial algebra by the ideal generated by `X ^ n`.
The orders can vary independently between factors. -/
theorem openMul_of_truncatedProduct {D : Type*} [NormedRing D] [NormedAlgebra ℂ D]
    {ι : Type*} [Finite ι] (n : ι → ℕ)
    (e : D ≃ₐ[ℂ] (∀ i, AdjoinRoot ((X : ℂ[X]) ^ n i))) : OpenMul D := by
  let : NormedCommRing D := { ‹NormedRing D› with
    mul_comm := fun x y => e.injective (by rw [map_mul, map_mul, mul_comm]) }
  let : ∀ i, FiniteDimensional ℂ (AdjoinRoot ((X : ℂ[X]) ^ n i)) :=
    fun i => (monic_X_pow (n i)).finite_adjoinRoot
  let : Fintype ι := Fintype.ofFinite ι
  let : FiniteDimensional ℂ D :=
    Module.Finite.of_surjective e.symm.toLinearEquiv.toLinearMap e.symm.surjective
  obtain ⟨t, ht⟩ := truncatedProduct_generator n
  apply openMul_of_generator (e.symm t)
  intro x
  obtain ⟨p, hp⟩ := ht (e x)
  exact ⟨p, by rw [aeval_algHom_apply, hp, e.symm_apply_apply]⟩

end OpenMultiplication
